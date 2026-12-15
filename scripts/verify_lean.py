"""Build the ice entropy library and audit the strict three-dimensional theorem.

Run without arguments for the Lean build, statement checks and axiom audit.
Use --replay to check the exported proof with all three bundled checkers.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT/"lean"
ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
STRICT = "IceEntropy.ThermodynamicLimit.sIc_lt_sIh"
MODULES = {
    "DiamondStrip": ("check", "certified", "all_lengths"),
    "PlaneCorners": ("center", "facet", "same", "opposite", "separation"),
    "AngularEnvelope": ("barrier", "envelope", "good_angles", "impossible"),
    "AngularRigidity": ("small_error", "chain_rule", "remainder",
                        "endpoint_contact", "distinct", "contact", "rigid"),
    "AngularSupport": ("unique", "valid_closed", "projection", "completion"),
    "CornerDrop": ("flat", "constant", "full_drop", "segment", "top", "sides",
                   "drop", "lift", "response"),
    "TransverseResponse": ("flip", "background", "vanishing", "linearization",
                           "all_moments", "prescribed"),
    "PeriodicFlows": ("cutMargin", "cutFailure", "blend", "entropyGain"),
    "StackingRigidity": ("dyadic_gram",),
    "ClosedIce": ("partition_ice_eq_count", "color_to_arrow"),
    "Rewire": ("log_bound",),
    "BoxLimit": ("compare", "exists_limit"),
    "ThermodynamicLimit": ("valid", "unique", "sIc_lt_sIh"),
    "BoxRates": ("ic_rate", "ih_rate"),
    "PeriodicRate": ("trace_count", "rate_true", "rate_false"),
    "PositivePerron": ("exists_data",),
    "WordComparison": ("compare",),
    "PeriodicExtrema": ("extrema", "all_equal"),
    "WordBasis": ("relation", "flip"),
    "CutTransfer": ("bound",),
    "SeamSensitivity": ("of_diff",),
    "ParityPaths": ("exists_window",),
    "RectangularPatch": ("card_eq", "connected"),
    "TranslatePacking": ("packing",),
    "TileAction": ("Toggle.skew", "sheet"),
    "LocalTrace": ("trace_change", "mean", "of_slabs"),
    "WordGain": ("word_gain",),
    "OpenWalsh": ("inversion", "odd_zero", "bound"),
    "FiniteRigidity": ("compare", "balanced", "tests"),
    "BulkRigidity": ("weak", "window", "strict_of_contrast"),
    "SurfaceTests": ("equal", "strict"),
    "SurfaceDerivative": ("contact_ae",),
    "SurfaceContraction": ("of_shift",),
    "AngularCompletion": ("line_strict", "angular"),
    "AngularRays": ("affine", "full_drop"),
    "TentExclusion": ("tent", "exclude"),
    "TentProfile": ("positive", "exists_slope"),
    "CornerScaling": ("homogeneous", "convergence"),
    "SawtoothOrder": ("ordered_bottom", "decreasing"),
    "CornerBarrier": ("profile_eq", "eventual_barrier"),
    "InsertedPlane": ("local_upper", "inserted_drop"),
    "Lobachevsky": ("integrable", "slope", "transverse_pos"),
    "FacetChoice": ("saturated_pos", "saturated_nonneg", "middle_zero"),
    "ResponseLaw": ("continuous", "attained", "lift", "endpoints"),
    "RectangleAverage": ("response",),
    "RectangleSplit": ("split_three",),
    "HeightAverage": ("first_limit", "second_lower"),
    "LipschitzHeight": ("primitive",),
    "PlanarResponse": ("endpoint", "middle", "lower", "sign"),
    "OneSidedResponse": ("trial", "nonpositive", "prescribed_le"),
    "ForcedScores": ("Problem.linear_test", "Problem.force"),
    "VariationalGap": ("common", "separates", "strict_of_variational_data"),
    "MolecularConstant": ("tendsto_count", "weak", "strict", "ic_lt_ih", "unequal"),
    "CountGap": ("equal_size", "log_ratio", "limit", "exponential"),
    "CapCone": ("same_pairs_opposite_four_port_signs",),
    "AngularAnchor": ("anchor",),
    "AngularDomination": ("both",),
    "AngularRepresentation": ("pair",),
    "PointwiseSupport": ("valid_ae",),
    "FunctionalChart": ("angular",),
    "CostSeparation": ("separate",),
    "AngularDefect": ("variation", "of_profile"),
    "ReserveMix": ("mix",),
    "ReserveIntegral": ("comparison",),
    "SlabPenalty": ("limit",),
    "LogTrial": ("admitted",),
    "LogTarget": ("integral", "error"),
    "LogFirstVariation": ("estimate",),
    "HomogeneousChart": ("angular",),
    "LogEnvelope": ("comparison",),
    "StrictComparison": ("reserve", "flip"),
    "ProfileCharts": ("tent", "sawtooth"),
    "FacetStrict": ("averaging", "strict_D"),
    "UniqueResponse": ("unique", "exists_response"),
    "PlanarCost": ("exists_planar", "convex"),
    "MixedSquare": ("exists_mixed",),
    "ProjectedStrict": ("strict",),
    "DerivedDensities": ("derive",),
    "WeakEnergy": ("lower",),
    "WeakExchange": ("comparison",),
    "LogWeak": ("weak",),
    "LogStability": ("stable",),
    "LogJacobian": ("integral",),
    "PhysicalPatch": ("transfer",),
    "PlanarBlowup": ("solves",),
    "PhysicalCorners": ("no_tent", "full_drop"),
    "StepProblem": ("step_response", "two_tests"),
    "TrailMinimum": ("packing_card", "exists_mark"),
    "FlowHall": ("feasible", "integral_feasible", "Join.cuts", "Annulus.estimate", "maximize"),
    "Grid3": ("iso", "mean_bound"),
    "GridIce": ("annulus", "splice_integer", "quiet_flat", "patch_integer",
                "approximate", "even_approx", "erase"),
    "LocalEdit": ("bound",),
    "Trail": ("intensity", "stability", "exchange"),
    "PairGraph": ("two_labels", "color", "sum_twins", "replace", "archive_inj", "policy",
                  "compare", "wall", "current_lower", "carve", "transfer", "threshold",
                  "vanishing_signal", "drift_le", "pressure_limit", "Exposed.concentrates",
                  "vertical_eq", "contact_boundary", "entropy_continuous", "interior_contact",
                  "FaceUnique.unique", "FaceUnique.strict", "contact_unique", "entropy_strict",
                  "entropy_edge", "entropy_center", "diamondCost_nonneg", "diamondCost_zero",
                  "diamond_bulk", "observed_limit", "flat_lower", "uniform_recovery",
                  "price_cover", "uniform_upper"),
    "Replica": ("vertex", "independent", "Positive.join", "Positive.correlation",
                "Positive.price", "Matching.dual", "Positive.pair", "Positive.submod"),
    "SurfaceBlocks": ("half_rate", "Assembly.lower_value", "Assembly.upper_value"),
    "OpenRouting": ("positive", "rowEquiv", "Packing.equivalence", "Packing.action_eq",
                    "Packing.cut_size", "sizes", "Packing.upper", "Packing.smooth_lower", "submod"),
    "OpenSheets": ("walk_count", "exposed", "law", "equal_faces"),
    "Prism": ("image_place", "frame_order", "Frame.pack", "Frame.valid", "Supported.sealed",
              "Earns.rate", "Frame.upper", "Frame.lower", "two_frames", "compare",
              "jensen", "extract", "Averaged.limit", "Trial.cut_ok", "Trial.recover",
              "overhead_limit", "periodic", "law_submod", "law_high", "law_low"),
    "Mesh": ("marks_mem", "Stack.div", "Flow.Div.rebuild_down", "Chart.mean", "rect_chart",
             "Weights.convex", "sampled", "sample_close", "priced_le", "Flow.Div.compress",
             "RegularRows.compress", "recover_marks", "score_eq", "upper", "Sealed.trial",
             "Sealed.earns", "lower", "compare", "Kernel.energy_le", "group_energy",
             "compress_lower", "uniform", "has_kernel", "kernel_approx", "finite_height",
             "small_energy", "primitive", "find_slice", "bridge", "Free.subtract",
             "regular_slice", "free_to_sealed", "price_lip", "surface",
             "law_price", "moment", "submod", "approximation", "rules",
             "compact_record", "blend_net", "maximize", "Wins.realize", "Rules.transfer",
             "dot_project", "regularizer_grad", "Rules.response", "project_drift",
             "Rules.stable", "Rules.translation", "symmetric_error", "even_value",
             "Free.net_scale", "shrunk_step"),
    "Lag": ("phase_eq", "opposite_le", "delay_div", "Ready.good", "smooth_ready",
            "smooth_cost", "Ready.transport", "switching", "CanSwitch.lower", "CanSwitch.upper"),
    "Slow": ("pack_avg", "blocks", "project_profile", "data_budget", "data_extent",
             "reference.shift", "reference.trace_integral", "smooth_value", "collapse_net",
             "same_trace", "close_trace", "primitive_profile", "gain_close", "data_test",
             "free_trial", "comparison", "Path.extract", "Middle.pos", "reading_limit",
             "reference.vary", "Profiles.value", "Profiles.interior", "strip_deviation",
             "strip_affine", "find_strip", "clearance", "Clearance.pick", "settings",
             "period_length", "resolutions", "select_grid", "Grid.testing", "stage",
             "incompatible", "refining", "locate", "reject", "impossible"),
    "Localize": ("insert_div", "Patch.valid", "Patch.value", "local_upper", "mask_fits",
                 "mask_loss", "mask_overhead", "Scales.value", "Scales.drift",
                 "coarse_deviation", "Room.cutoff", "Room.exchange", "repair_div",
                 "repair_mean", "Room.extract", "both_budget", "pin_controls",
                 "both_small", "floor_le", "flat_trial", "Scalar.nonneg", "Room.relative",
                 "Room.incoming", "Room.outgoing", "Room.transfer", "controls_deviation",
                 "Room.compares", "plans", "Plan.localize"),
    "Fast": ("stable_near", "vertical", "room_to_return", "solve", "short_return",
             "sealing", "improve", "rectified", "flip", "sign_test", "witness", "localized",
             "charge_least", "at_least", "lift_optimal", "separation", "adjust",
             "observation_bound", "LimitData.estimate", "LimitData.nonpositive", "identify",
             "force_tame", "forced_match", "sample_limit", "recover", "Frame.attainable",
             "Frame.upper", "Frame.identify_test", "Frame.response_le", "Frame.obstruction"),
    "ScalarGrid": ("sample_valid", "Valid.represent", "Presents.bottom", "box_integral",
                   "grouped", "Tangent.cell", "avg_limit", "price_limit", "avg_le",
                   "exhaust", "observation_eq", "compact", "select", "lower"),
    "Minors": ("lift_mul", "peak_bound", "peak_witness", "sub_bound"),
    "Honey": ("minor_lower", "minor_open", "row_bound", "full_lower", "full_upper",
              "full_limit", "read_bij", "full_factor", "face_integral",
              "Supports.upper", "Supports.lower", "Supports.at_crossing", "Supports.unique",
              "winner_supports", "face_unique", "sine_winner", "difference_eq",
              "face_entropy", "face_strict"),
    "DiamondBackground": ("unique", "select_continuous", "rho_small", "rho_limit", "m_continuous",
                          "attained", "lower", "horizontal_margin", "m_zero", "m_le_zero_force",
                          "gain", "m_convex", "support_bound", "measurable_support",
                          "reference_zero", "excess_nonneg", "uniform_gap", "excess_zero_iff",
                          "vertical_control", "regular_height", "good_slice"),
    "CommonReward": ("telescope", "equal", "Common.values"),
    "DiamondTests": ("two_tests", "Comparison.trials", "Lifted.of_common", "strict_of_localization"),
}


def lean_checks():
    print("\n* Lean verification of the strict theorem and library axiom audit",flush=True)
    names = ["IceEntropy."+s+"."+t for s in MODULES for t in MODULES[s]]
    commands = ["import IceEntropy"]
    commands.extend("#print axioms "+name for name in names)
    subprocess.run(["lake","build","IceEntropy"],cwd=LEAN,check=True)
    audit = subprocess.run(["lake","env","lean","Audit.lean"],cwd=LEAN,
                           stdout=subprocess.PIPE,encoding="utf-8")
    print(audit.stdout)
    audit.check_returncode()
    count = re.search(r"Kernel axiom audit passed .* in (\d+) modules\.",audit.stdout)
    if not count or int(count.group(1)) != 1+len(list((LEAN / "IceEntropy").rglob("*.lean"))):
        raise ValueError("The Lean root must import every library module.")
    result = subprocess.run(["lake","env","lean","--stdin"],cwd=LEAN,
                            input="\n".join(commands)+"\n",
                            stdout=subprocess.PIPE,encoding="utf-8")
    print(result.stdout)
    result.check_returncode()
    allowed = set(ALLOWED_AXIOMS)
    for name in names:
        lines = [line for line in result.stdout.splitlines() if "'"+name+"'" in line]
        if len(lines) != 1:
            raise ValueError("missing or repeated axiom report for "+name)
        msg = lines[0]
        if "does not depend on any axioms" not in msg:
            if "depends on axioms: [" not in msg or not msg.endswith("]"):
                raise ValueError(msg)
            if not set(msg.split("[")[-1][:-1].split(", ")) <= allowed:
                raise ValueError(msg)
    print("Checked the axiom reports for",len(names),"declarations.")


def replay_strict():
    """Export the actual theorem and its dependencies once, then check that same file."""
    with tempfile.TemporaryDirectory(prefix="replay-strict-", dir=LEAN/".lake") as tmp:
        proof = Path(tmp)/"strict.ndjson"
        print("\n* Exporting", STRICT, flush=True)
        with proof.open("wb") as stream:
            subprocess.run(["lake", "env", "leanexport", "IceEntropy.StrictEntropy",
                            "--", STRICT], cwd=LEAN, stdout=stream, check=True)
        config = Path(tmp)/"nanoda.json"
        config.write_text(json.dumps({
            "export_file_path": str(proof),
            "permitted_axioms": ALLOWED_AXIOMS,
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_declars": [STRICT, "IceEntropy.ThermodynamicLimit.sIc",
                           "IceEntropy.ThermodynamicLimit.sIh"],
            "pp_options": {"proofs": False},
            "pp_to_stdout": True,
            "print_success_message": True,
        }), encoding="utf-8")
        for args in (["leanchecker", "--from-export", str(proof)],
                     ["lean4lean", "--import", str(proof)],
                     ["nanoda_bin", str(config)]):
            print("\n* Replaying with", args[0], flush=True)
            check = subprocess.run(["lake", "env", *args], cwd=LEAN,
                                   stdout=subprocess.PIPE, encoding="utf-8")
            print(check.stdout, flush=True)
            check.check_returncode()
            if args[0] == "nanoda_bin" and "theorem "+STRICT+" " not in check.stdout:
                raise ValueError("The exported strict theorem was not printed by nanoda.")
    print("Three checkers accepted the exported proof of", STRICT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true",
                        help="also replay the exported proof with leanchecker, "
                             "lean4lean and nanoda_bin")
    options = parser.parse_args()
    lean_checks()
    if options.replay:
        replay_strict()


if __name__ == "__main__":
    main()
