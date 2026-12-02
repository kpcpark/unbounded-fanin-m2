"""Zero-dependency CLI runner for `m2_unbounded_fanin_verify.py`."""
from __future__ import annotations

import json
from pathlib import Path
import sys

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import m2_unbounded_fanin_verify as mv  # noqa: E402


def main() -> int:
    res = mv.run_all_m2_verifications()
    summary = {
        "all_passed": res["all_passed"],
        "strassen_m2_passed": res["strassen_m2"]["passed"],
        "orbit_upper_bounds_passed": res["orbit_upper_bounds"]["passed"],
        "gl2_orbit_partition_passed": res["gl2_orbit_partition"]["passed"],
        "single_minor_pure_cubes_passed": res["single_minor_pure_cubes"]["passed"],
        "strassen_commutator_and_f2_c2_passed": res["strassen_commutator_and_f2_c2"]["passed"],
        "psi_and_orbit3a_obstructions_passed": res["psi_and_orbit3a_obstructions"]["passed"],
        "char2_branch_lemmas_passed": res["char2_branch_lemmas"]["passed"],
    }
    print(json.dumps(summary, indent=2, default=str))
    return 0 if res["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
