"""Package the ice paper and typeset the exact ZIP contents with pdfLaTeX."""
from __future__ import annotations

import hashlib
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "paper" / "arxiv"
ZIP = ROOT / "output" / "arxiv" / "ice-entropy-lean.zip"
PDF = ROOT / "output" / "pdf" / "ice-entropy-lean.pdf"


def sources() -> dict[str, bytes]:
    """Include the main document, its sections and the PDF figures they use."""
    main = (SRC / "main.tex").read_text(encoding="utf-8")
    sections = re.findall(r"^\\input\{([a-z0-9-]+)\}$", main, flags=re.MULTILINE)
    if not sections or len(set(sections)) != len(sections) or "main" in sections:
        raise ValueError("Expected distinct section names in main.tex")
    files = {}
    for name in ["main", *sections]:
        path = SRC / f"{name}.tex"
        content = path.read_text(encoding="utf-8")
        if name != "main" and re.search(r"\\(?:input|include|documentclass)\b", content):
            raise ValueError(f"Unexpected nested input or document class in {name}.tex")
        files[path.name] = content.encode("utf-8")
        for figure in re.findall(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", content):
            if not re.fullmatch(r"figures/[a-z0-9-]+\.pdf", figure):
                raise ValueError(f"Unexpected figure path in {path.name}: {figure}")
            files[figure] = (SRC / figure).read_bytes()
    return files


def build() -> None:
    engine = shutil.which("pdflatex")
    if not engine:
        raise SystemExit("Install pdfLaTeX with AMS, geometry, graphicx, xcolor and hyperref.")
    with TemporaryDirectory(prefix="ice-arxiv-") as tmp:
        work = Path(tmp)
        archive = work / ZIP.name
        with ZipFile(archive, "w") as z:
            for name, content in sources().items():
                # Fixed timestamps and line endings make the source archive reproducible.
                info = ZipInfo(name, (2026, 12, 15, 0, 0, 0))
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                z.writestr(info, content, compress_type=ZIP_DEFLATED, compresslevel=9)
        tree = work / "source"
        tree.mkdir()
        with ZipFile(archive) as z:
            if z.testzip() is not None:
                raise RuntimeError("Damaged ZIP entry")
            z.extractall(tree)
            print(f"Source archive contains {len(z.namelist())} files including figures")
        cmd = [engine, "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
               "-file-line-error", "main.tex"]
        for _ in range(3):
            process = subprocess.run(cmd, cwd=tree, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if process.returncode:
                raise SystemExit(process.stdout.decode(errors="replace")[-3000:])
        log = (tree / "main.log").read_text(errors="replace")
        issues = [line for line in log.splitlines() if re.search(
            r"Warning:|Overfull \\[hv]box|destination with the same identifier|Missing character:", line)]
        if issues:
            raise SystemExit("\n".join(issues))
        pdf = tree / "main.pdf"
        if not pdf.is_file():
            raise RuntimeError("No PDF produced")
        print(next(line for line in log.splitlines() if "Output written on" in line))
        for new, dest in [(archive, ZIP), (pdf, PDF)]:
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(new, dest)
            digest = hashlib.sha256(dest.read_bytes()).hexdigest()
            print(f"{digest}  {dest.relative_to(ROOT)}")


if __name__ == "__main__":
    build()
