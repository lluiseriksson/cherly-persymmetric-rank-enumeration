#!/usr/bin/env python3
"""Verify exact parity between paper/main.tex table cells, verify_summary.json,
and lean/AuditAxioms.lean audited declarations.
"""

from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def extract_table_rows(tex: str, label: str) -> list[list[str]]:
    pat = rf"\\label\{{{re.escape(label)}\}}(.*?)\\end\{{tabular\}}"
    m = re.search(pat, tex, re.S)
    assert m, f"Missing table label {label}"
    body = m.group(1)
    m2 = re.search(r"\\midrule(.*?)\\bottomrule", body, re.S)
    assert m2, f"Missing midrule/bottomrule in {label}"
    rows = []
    for line in m2.group(1).strip().splitlines():
        line = line.strip()
        if not line or line.startswith("%"):
            continue
        assert line.endswith(r"\\"), f"Unexpected row ending in {label}: {line}"
        cells = [c.strip().replace("$", "") for c in line[:-2].split("&")]
        rows.append(cells)
    return rows


def main() -> None:
    tex = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    summary = json.loads((ROOT / "verify_summary.json").read_text(encoding="utf-8"))

    # 1. Check author name and zero forbidden dashes
    assert "Lluis Eriksson" in tex
    assert "Lluís" not in tex
    tex_prose = tex.replace("leanchecker --fresh", "leanchecker FRESH")
    for bad in ("—", "–", "--"):
        assert bad not in tex_prose, f"Forbidden dash {bad!r} found in paper/main.tex"

    # 2. Parse Table 1 (tab:headlines) and match verify_summary.json["headlines"]
    hl = summary["headlines"]
    key_map = {
        r"\Gamma_8(4, 8; 2)": "gamma_8_n4_k8_q2",
        r"\Gamma_7(4, 8; 2)": "gamma_7_n4_k8_q2",
        r"\Gamma_6(3, 6; 2)": "gamma_6_n3_k6_q2",
        r"\Gamma_5(3, 6; 2)": "gamma_5_n3_k6_q2",
        r"\Gamma_4(2, 4; 3)": "gamma_4_n2_k4_q3",
        r"\Gamma_3(2, 4; 3)": "gamma_3_n2_k4_q3",
        r"\Gamma_4(2, 4; 4)": "gamma_4_n2_k4_q4",
        r"\Gamma_3(2, 4; 4)": "gamma_3_n2_k4_q4",
        r"\Gamma_8(4, 9; 2)": "gamma_8_n4_k9_q2",
        r"c_2(7, 4, 3)": "c_q2_k7_d4_s3",
        r"c_2(8, 5, 4)": "c_q2_k8_d5_s4",
        r"c_3(5, 3, 2)": "c_q3_k5_d3_s2",
        r"c_4(4, 2, 2)": "c_q4_k4_d2_s2",
        r"a_7^{(8)}(2^9; 2)": "a7_8_k9_q2",
        r"a_7^{(8)}(2^{10}; 2)": "a7_8_k10_q2",
    }
    rows1 = extract_table_rows(tex, "tab:headlines")
    assert len(rows1) == len(key_map)
    for qty, _, val_str, _ in rows1:
        assert qty in key_map, f"Unmapped headline row: {qty}"
        expected = str(hl[key_map[qty]])
        assert val_str == expected, f"Headline mismatch for {qty}: tex={val_str} vs json={expected}"

    # 3. Parse Table 2 (tab:boundary)
    rows2 = extract_table_rows(tex, "tab:boundary")
    bex = summary["boundary_exceptions"]
    assert len(rows2) == len(bex)
    for row, rec in zip(rows2, bex):
        n, i, k, tval, pval, corr = [int(x) for x in row]
        assert (n, i, k, tval, pval, corr) == (
            rec["n"], rec["i"], rec["k"], rec["true_gamma"], rec["poly_value"], rec["correction"]
        )

    # 4. Parse Table 3 (tab:subleading)
    rows3 = extract_table_rows(tex, "tab:subleading")
    sub = summary["a_subleading_q2"]
    assert len(rows3) == len(sub)
    for i_str, a_str, b_str in rows3:
        rec = sub[i_str]
        assert a_str == rec["a_exact_str"], f"a({i_str}) mismatch: {a_str} != {rec['a_exact_str']}"
        assert int(b_str) == rec["b_exact"], f"b({i_str}) mismatch: {b_str} != {rec['b_exact']}"

    # 5. Check Lean declaration count parity (AuditAxioms.lean vs paper/main.tex)
    audit = (ROOT / "lean" / "AuditAxioms.lean").read_text(encoding="utf-8")
    decls = re.findall(r"#print axioms CherlyPersymmetric\.([A-Za-z0-9_]+)", audit)
    assert len(decls) == 31, f"Expected 31 audited Lean declarations, got {len(decls)}"
    for name in decls:
        escaped = name.replace("_", r"\_")
        assert escaped in tex, f"Lean declaration {name} missing from paper/main.tex"

    print(f"TEX PARITY PASSED: {len(rows1)} headlines, {len(rows2)} boundary rows, "
          f"{len(rows3)} subleading rows, {len(decls)} Lean declarations")


if __name__ == "__main__":
    main()
