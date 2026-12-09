import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))
import verify_zero_float as vzf  # noqa: E402


@pytest.fixture(scope="module")
def loaded_data():
    atlas = json.loads((ROOT / "data" / "atlas_d4_to_d7.json").read_text(encoding="utf-8"))
    core = json.loads((ROOT / "data" / "core_witnesses.json").read_text(encoding="utf-8"))
    w77 = json.loads((ROOT / "data" / "witness_77_k456.json").read_text(encoding="utf-8"))
    return atlas, core, w77


def test_c01_ast_zero_float():
    res = vzf.cert_C01_ast_zero_float()
    assert res["passed"] and res["violations"] == []


def test_c02_1v_classification(loaded_data):
    atlas, core, _ = loaded_data
    res = vzf.cert_C02_1v_classification(atlas, core)
    assert res["counts"]["4"]["survivors"] == 0
    assert res["counts"]["5"]["survivors"] == 2
    assert res["counts"]["6"]["survivors"] == 3
    assert res["counts"]["7"]["survivors"] == 73


def test_c03_pairs_and_757(loaded_data):
    _, core, _ = loaded_data
    res = vzf.cert_C03_pairs_and_757(core)
    assert res["pairs"]["5_5"]["survivors"] == 0
    assert res["pairs"]["5_6"]["survivors"] == 0
    assert res["pairs"]["6_6"]["survivors"] == 0
    assert res["pairs"]["6_7"]["survivors"] == 0
    assert res["pairs"]["5_7"]["survivors"] == 1
    assert res["triple_757_overlaps_verified"] == [0, 1, 2, 3]


def test_c04_77_k456_and_c7(loaded_data):
    atlas, core, w77 = loaded_data
    res = vzf.cert_C04_77_k456_and_c7(atlas, core, w77)
    assert res["c7_exact"] == 4
    assert res["verified_witnesses_total"] == 2608
    assert len(res["survivors_k4"]) == 3


def test_c05_pair_58_codeg4(loaded_data):
    _, core, _ = loaded_data
    res = vzf.cert_C05_pair_58_codeg4(core)
    assert res["classes"]["K5"]["2v_witnesses_verified"] == 43
    assert res["classes"]["K5_minus_e"]["2v_witnesses_verified"] == 102


def test_c06_d8_and_d9_caps(loaded_data):
    atlas, core, _ = loaded_data
    res = vzf.cert_C06_d8_and_d9_caps(atlas, core)
    assert res["d8_n5_3"]["survivors"] == 0
    assert res["d9_heavy_caps"]["4heavy"]["unique_configs_verified"] == 216
    assert res["d9_heavy_caps"]["3heavy_1light"]["unique_configs_verified"] == 783
    assert res["d9_heavy_caps"]["3heavy_1deg6"]["unique_configs_verified"] == 349


def test_c07_exact_Q_discharging():
    res = vzf.cert_C07_exact_Q_discharging()
    assert res["threshold"] == "249/35"
    assert len(res["tight_families_hitting_249_35"]) == 5


def test_c08_inventory_and_adversarial(loaded_data):
    _, core, w77 = loaded_data
    res = vzf.cert_C08_witness_totals_and_corruption_check(core, w77)
    assert res["counts"]["total_cluster_witnesses"] == 4540
    assert res["corrupted_witnesses_rejected"] == 3


def test_w4_full_link_clearing_explicit(loaded_data):
    _, core, _ = loaded_data
    w4 = core["1v_nonstar_witnesses"]["5"]["G50"]
    assert len(w4["P"]) == 4 and len(w4["F"]) == 8
    assert all(0 not in e for e in w4["F"])


def test_k6_minus_2e_explicit(loaded_data):
    _, core, _ = loaded_data
    g = core["1v_nonstar_witnesses"]["6"]["G206"]
    assert len(g["P"]) == 5 and len(g["F"]) == 10


def test_exact_lp_optimality_over_Q():
    e = Fraction(4, 35)
    a = Fraction(11, 4) * e
    b = (Fraction(8) - 7 * e) / 12
    g6 = (1 + e) / 6
    g7 = e / 4
    assert a == Fraction(11, 35)
    assert b == Fraction(3, 5)
    assert g6 == Fraction(13, 70)
    assert g7 == Fraction(1, 35)
    assert 3 * b + a == 2 + e
    assert 3 * b + 3 * g7 == 2 - e
    assert 2 * b + 2 * a + 2 * g7 == 2 - e


def test_cli_verify_zero_float_runs_clean():
    proc = subprocess.run(
        [sys.executable, str(ROOT / "src" / "verify_zero_float.py")],
        capture_output=True, text=True, check=True,
    )
    assert "ALL 8/8 ZERO-FLOAT PURE-STDLIB CERTIFICATES PASSED!" in proc.stdout
    manifest = json.loads((ROOT / "verification" / "MANIFEST.json").read_text(encoding="utf-8"))
    assert len(manifest["certificates"]) == 8
