# 冰 I 的质子构型残余熵

**截至 2026-11-29。** 在理想等权冰规则下，令 $w=\lim Z(G)^{1/|V(G)|}$，每个水分子的构型残余熵为 $k_B\log w$。

$$
1.50645556 < w_{\mathrm{Ic}}\leq w_\sigma\leq w_{\mathrm{Ih}}<1.5134461,
\qquad w_{\mathrm{Ic}}<1.5129971 .
$$

这里 $\sigma$ 是按整层统一配准的任意周期冰 I 堆叠。立方最小性由共同 Perron 几何平均与三维局部极限给出。六方最大性已有 Chen–Ran 的证明。三维端点 $w_{\mathrm{Ih}}=w_{\mathrm{Ic}}$ 是否成立仍然开放。

| 日期 | 证明与复核进度 |
| --- | --- |
| 11 月 8–9 日 | 建立冰规则与层转移定义。证明通量块原始性、平移商降维及低通量等谱；得到固定截面的精确等号与严格谱差。 |
| 11 月 16–19 日 | 自由半空间路线得到条件定理。立方自由面若存在局部反演不对称，Ih 的体积熵严格更大。项目内逐引理复核完成，真实自由面上的前提仍待证。 |
| 11 月 19–20 日 | H、Ha 路线定位短回路差、局部恢复障碍、零墙柱的正收益和完整平直墙的负修正。首次真实横向周期加倍有严格正增益，三维级数的有符号尾项仍待控制。 |
| 11 月 29 日 | 证明周期冰 I 多型的立方最小性。重验至长度 24 的闭迹枚举和两个 21 位切面算子的整数不等式，得到上列三维熵界。同轮给出非正则欧拉图的加权圈下界。 |

## 成果

- [Lean 4 源码](lean/IceEntropy.lean)包含冰规则定义、有限和的 Schur 界、接帽与恢复引理、Ha-6 至 Ha-11 的有限证书及适用的代数部分。三维最小性、最新熵界和自由面条件定理的完整论证见论文。
- [研究推导与进度记录](RESEARCH.md)梳理论证依赖、有限证据和各路线留下的缺口。
- [堆叠极值与三维熵界 TeX](paper/stacking-entropy.tex) · [PDF](paper/stacking-entropy.pdf)
- [自由面严格性条件 TeX](paper/free-face-criterion.tex) · [PDF](paper/free-face-criterion.pdf)

## 构建

使用 [Elan](https://github.com/leanprover/elan)。Lake 会按锁定的版本获取 Lean 4 和 Mathlib，缓存可加快首次构建。

~~~sh
cd lean
lake exe cache get
lake build
~~~

两份 TeX 均自带参考文献。从仓库根目录运行下面的命令，在 TeX 输出目录生成对应 PDF。

~~~sh
cd paper
for name in stacking-entropy free-face-criterion; do
    pdflatex -halt-on-error "$name.tex"
    pdflatex -halt-on-error "$name.tex"
done
~~~
