"""Validate literal contract and axiom checks. Run under the pinned Lake environment."""
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).parent.resolve()
THEOREMS = set("""
Hu.point_degree Hu.Star.shape_paths Hu.Star.bottleneck Hu.Star.certify Hu.Star.query_path
Hu.Data.sound Hu.Data.grow_ready Hu.seed_two Hu.seed_three Hu.seed_four Hu.family
Hu.Five.five_rule Hu.Five.lower_two Hu.Star.shared Hu.Shared.level_two
Hu.Star.isTree Hu.Star.fundamental Hu.Star.edge_property Hu.Star.nearest_root Hu.common_tree
Hu.witnesses Hu.lower Hu.sharp Hu.classification Hu.path_pair
Hu.lower_one Hu.values_order Hu.numerical_order Hu.hierarchy
positive_iff order_bound Twins.order Twins.fresh Twins.same_table Twins.after_iff Twins.sharp
cut_characterization insert_threshold edgeReachable_iff submodular
Spec.cross_iff Spec.query_iff exhaustive_spec accept_sound prepare_spec checkedValue_iff
fastAccept_eq fastValueOK_eq checkedIndex_spec build_spec build_value_iff
build_improves_iff query_correct safeQuery_correct fromScratch_correct fromFlow_correct
methods_agree verifyOnly_correct arbitrary_query Controls.false_negative Controls.false_positive
""".split())
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    source = (HERE / "Audit.lean").read_text(encoding="utf-8")
    tests = (HERE / "Controls.lean").read_text(encoding="utf-8")
    count = lambda text: len(re.findall(r"^example\b",text,re.M))
    if count(source) != len(THEOREMS)+1 or count(tests) != 21:
        raise ValueError("unexpected number of contracts and examples")
    proc = subprocess.run(["lean","-DwarningAsError=true","Audit.lean"],cwd=HERE,text=True,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    sys.stdout.write(proc.stdout)
    proc.check_returncode()
    seen = set()
    for name, listing in re.findall(
            r"'CutUpdate\.([\w.]+)' depends on axioms:\s*\[([^\]]*)\]",proc.stdout):
        used = {ax.strip() for ax in listing.split(",")}
        if name in seen or not used.issubset(ALLOWED):
            raise ValueError(f"{name}: duplicate or unexpected axioms {used}")
        seen.add(name)
    if seen != THEOREMS:
        raise ValueError(f"mismatched theorem names: {seen ^ THEOREMS}")
    if tests.count("decide +kernel")+source.count("decide +kernel") != 27:
        raise ValueError("missing kernel control")
    print(f"PASS: {len(seen)} literal contracts and axiom lists, 27 kernel reductions in Controls and Audit")


if __name__ == "__main__":
    main()
