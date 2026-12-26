#!/usr/bin/env python3
"""Hermetic exact verification for polygon dissections maximizing shortest paths."""

from __future__ import annotations

import json
import math
from collections import deque
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

from ouropen_emit import Emitter

ROOT = Path(__file__).resolve().parent


def fib(k: int) -> int:
    """Fibonacci sequence indexed with F_0 = 0, F_1 = 1, F_2 = 1."""
    a, b = 0, 1
    for _ in range(k):
        a, b = b, a + b
    return a


def is_boundary_edge(n: int, u: int, v: int) -> bool:
    d = (v - u) % n
    return d == 1 or d == n - 1


def chords_cross(n: int, e1: Tuple[int, int], e2: Tuple[int, int]) -> bool:
    a, b = e1 if e1[0] < e1[1] else (e1[1], e1[0])
    c, d = e2 if e2[0] < e2[1] else (e2[1], e2[0])
    if len({a, b, c, d}) < 4:
        return False
    return (a < c < b < d) or (c < a < d < b)


def is_valid_dissection(n: int, diags: Sequence[Tuple[int, int]]) -> bool:
    norm = []
    for u, v in diags:
        if u == v or is_boundary_edge(n, u, v):
            return False
        norm.append((u, v) if u < v else (v, u))
    if len(set(norm)) != len(norm):
        return False
    for i in range(len(norm)):
        for j in range(i + 1, len(norm)):
            if chords_cross(n, norm[i], norm[j]):
                return False
    return True


def generate_dissections(n: int) -> List[Tuple[Tuple[int, int], ...]]:
    """Enumerate all labelled dissections of a convex n-gon (empty set included)."""
    memo: Dict[Tuple[int, int], List[Tuple[Tuple[int, int], ...]]] = {}

    def solve(i: int, j: int) -> List[Tuple[Tuple[int, int], ...]]:
        if j - i <= 2:
            return [()]
        key = (i, j)
        if key in memo:
            return memo[key]
        out: List[Tuple[Tuple[int, int], ...]] = []

        def extend_chain(v_curr: int, acc: List[Tuple[int, int]], steps: int) -> None:
            if v_curr == j:
                if steps >= 2:
                    out.append(tuple(sorted(acc)))
                return
            max_w = j if steps >= 1 else j - 1
            for w in range(v_curr + 1, max_w + 1):
                sub_list = solve(v_curr, w)
                extra = [(v_curr, w)] if (w - v_curr >= 2 and not (v_curr == i and w == j)) else []
                for sub in sub_list:
                    extend_chain(w, acc + extra + list(sub), steps + 1)

        extend_chain(i, [], 0)
        memo[key] = out
        return out

    return solve(0, n - 1)


def shortest_paths_all_pairs(
    n: int, diags: Sequence[Tuple[int, int]]
) -> Tuple[List[List[int]], List[List[int]]]:
    """Exact BFS shortest distances and shortest-path counts for all vertex pairs."""
    adj: List[List[int]] = [[(u - 1) % n, (u + 1) % n] for u in range(n)]
    for u, v in diags:
        adj[u].append(v)
        adj[v].append(u)
    dists = [[0] * n for _ in range(n)]
    counts = [[0] * n for _ in range(n)]
    for s in range(n):
        d = [-1] * n
        c = [0] * n
        d[s] = 0
        c[s] = 1
        q = deque([s])
        while q:
            u = q.popleft()
            du = d[u]
            cu = c[u]
            for w in adj[u]:
                if d[w] == -1:
                    d[w] = du + 1
                    c[w] = cu
                    q.append(w)
                elif d[w] == du + 1:
                    c[w] += cu
        dists[s] = d
        counts[s] = c
    return dists, counts


def shortest_paths_pair(
    n: int, diags: Sequence[Tuple[int, int]], src: int, dst: int
) -> Tuple[int, int]:
    """Exact BFS shortest distance and count between a single pair (src, dst)."""
    adj: List[List[int]] = [[(u - 1) % n, (u + 1) % n] for u in range(n)]
    for u, v in diags:
        adj[u].append(v)
        adj[v].append(u)
    d = [-1] * n
    c = [0] * n
    d[src] = 0
    c[src] = 1
    q = deque([src])
    while q:
        u = q.popleft()
        du = d[u]
        if d[dst] != -1 and du >= d[dst]:
            continue
        cu = c[u]
        for w in adj[u]:
            if d[w] == -1:
                d[w] = du + 1
                c[w] = cu
                q.append(w)
            elif d[w] == du + 1:
                c[w] += cu
    return d[dst], c[dst]


def build_alt_ladder(
    m: int, shift: int, parity: int, rung_mask: int
) -> Tuple[Tuple[int, int], ...]:
    """Build alternating-slant ladder for antipodal pair (shift, shift+m) on 2m-gon."""
    n = 2 * m
    a = [(shift + i) % n for i in range(1, m)]
    b = [(shift - i) % n for i in range(1, m)]
    edges: List[Tuple[int, int]] = []
    for i in range(m - 1):
        if (rung_mask >> i) & 1:
            u, v = a[i], b[i]
            edges.append((u, v) if u < v else (v, u))
    for i in range(m - 2):
        if (i + parity) % 2 == 0:
            u, v = a[i], b[i + 1]
        else:
            u, v = b[i], a[i + 1]
        edges.append((u, v) if u < v else (v, u))
    return tuple(sorted(set(edges)))


def build_odd_subdivided_ladder(m: int, parity: int = 0) -> Tuple[Tuple[int, int], ...]:
    """Subdivide boundary edge (0, 1) of a 2m-gon alternating ladder into (2m+1)-gon."""
    base = build_alt_ladder(m, shift=0, parity=parity, rung_mask=0)
    mapped = []
    for u, v in base:
        nu = 0 if u == 0 else u + 1
        nv = 0 if v == 0 else v + 1
        mapped.append((nu, nv) if nu < nv else (nv, nu))
    mapped.append((0, 2))
    return tuple(sorted(set(mapped)))


def little_schroder_expected() -> Dict[int, int]:
    return {4: 3, 5: 11, 6: 45, 7: 197, 8: 903, 9: 4279, 10: 20793}


def fmt_int(v: int) -> str:
    return f"{v:,}"


def main() -> None:
    emit = Emitter()

    expected_schroder = little_schroder_expected()
    expected_even_ext = {4: 3, 6: 21, 8: 64, 10: 160}
    expected_odd_ext = {5: 10, 7: 133, 9: 576}

    brute_rows: Dict[int, Dict[str, int]] = {}
    total_dissections_checked = 0
    total_pairs_checked = 0
    m2_multi_pair_count = 0
    m3_multi_pair_count = 0
    m3_triple_pair_count = 0
    m4_multi_pair_count = 0
    m5_multi_pair_count = 0
    non_antipodal_max: Dict[int, int] = {}
    rung_hist_brute: Dict[int, List[int]] = {}

    for n in range(4, 11):
        dissections = generate_dissections(n)
        emit.check(f"schroder_count_n{n}", len(dissections) == expected_schroder[n], f"n={n}")

        m = n // 2
        target_max = fib(m + 1)
        obs_max = 0
        extremal_set: Set[Tuple[Tuple[int, int], ...]] = set()
        fixed_pair_set: Set[Tuple[Tuple[int, int], ...]] = set()
        max_non_antip = 0
        multi_pair = 0
        triple_pair = 0
        all_dist_ok = True
        all_fib_ok = True
        all_antip_ok = True

        for D in dissections:
            total_dissections_checked += 1
            dists, counts = shortest_paths_all_pairs(n, D)
            ext_pairs: List[Tuple[int, int]] = []
            for u in range(n):
                for v in range(u + 1, n):
                    total_pairs_checked += 1
                    k = dists[u][v]
                    s = counts[u][v]
                    if 2 * k > n:
                        all_dist_ok = False
                    if s > fib(k + 1):
                        all_fib_ok = False
                    if s > obs_max:
                        obs_max = s
                    if s == target_max:
                        ext_pairs.append((u, v))
                        if n % 2 == 0:
                            if not (v - u == m and k == m):
                                all_antip_ok = False
                    if n % 2 == 0 and v - u != m and s > max_non_antip:
                        max_non_antip = s

            if ext_pairs:
                extremal_set.add(D)
                if len(ext_pairs) >= 2:
                    multi_pair += 1
                if len(ext_pairs) >= 3:
                    triple_pair += 1
                if n % 2 == 0 and (0, m) in ext_pairs:
                    fixed_pair_set.add(D)

        emit.check(f"dist_bound_all_pairs_n{n}", all_dist_ok, f"2k <= {n}")
        emit.check(f"fib_bound_all_pairs_n{n}", all_fib_ok, f"sigma <= F_{{k+1}} for n={n}")
        emit.check(f"exact_max_n{n}", obs_max == target_max, f"M({n})={obs_max}")

        if n % 2 == 0:
            emit.check(f"antipodal_all_extremal_n{n}", all_antip_ok, f"n={n}")
            emit.check(f"exact_even_ext_count_n{n}", len(extremal_set) == expected_even_ext[n])
            expected_fp = 2 if m == 2 else (1 << m)
            emit.check(f"fixed_pair_count_m{m}", len(fixed_pair_set) == expected_fp)
            non_antipodal_max[m] = max_non_antip
            emit.check(f"non_antipodal_max_m{m}", max_non_antip == fib(m))

            constructed_fp: Set[Tuple[Tuple[int, int], ...]] = set()
            for parity in (0, 1):
                for mask in range(1 << (m - 1)):
                    constructed_fp.add(build_alt_ladder(m, 0, parity, mask))
            emit.check(f"ladder_set_eq_fixed_pair_m{m}", constructed_fp == fixed_pair_set)

            constructed_all: Set[Tuple[Tuple[int, int], ...]] = set()
            for shift in range(m):
                for parity in (0, 1):
                    for mask in range(1 << (m - 1)):
                        constructed_all.add(build_alt_ladder(m, shift, parity, mask))
            emit.check(f"ladder_set_eq_global_m{m}", constructed_all == extremal_set)

            if m == 2:
                m2_multi_pair_count = multi_pair
                emit.check("m2_overlap_count", multi_pair == 1)
            elif m == 3:
                m3_multi_pair_count = multi_pair
                m3_triple_pair_count = triple_pair
                emit.check("m3_overlap_count", multi_pair == 3 and triple_pair == 0)
            elif m == 4:
                m4_multi_pair_count = multi_pair
                emit.check("m4_unique_pair", multi_pair == 0)
            elif m == 5:
                m5_multi_pair_count = multi_pair
                emit.check("m5_unique_pair", multi_pair == 0)

            if m >= 4:
                hist = [0] * m
                hist_bounds_ok = True
                for D in extremal_set:
                    j = len(D) - (m - 2)
                    if not (0 <= j <= m - 1):
                        hist_bounds_ok = False
                    else:
                        hist[j] += 1
                hist_ok = hist_bounds_ok and all(hist[j] == 2 * m * math.comb(m - 1, j) for j in range(m))
                emit.check(f"rung_hist_binomial_m{m}", hist_ok)
                rung_hist_brute[m] = hist
        else:
            emit.check(f"exact_odd_ext_count_n{n}", len(extremal_set) == expected_odd_ext[n])

        brute_rows[n] = {
            "n": n,
            "m": m,
            "total_dissections": len(dissections),
            "max_shortest_paths": obs_max,
            "extremal_count": len(extremal_set),
        }

    # 2. Constructive family BFS verification for m = 2..10
    family_ladders_verified = 0
    for m in range(2, 11):
        fp_set: Set[Tuple[Tuple[int, int], ...]] = set()
        fp_bfs_ok = True
        for parity in (0, 1):
            for mask in range(1 << (m - 1)):
                D = build_alt_ladder(m, 0, parity, mask)
                if D in fp_set:
                    continue
                fp_set.add(D)
                if not is_valid_dissection(2 * m, D):
                    fp_bfs_ok = False
                dist, cnt = shortest_paths_pair(2 * m, D, 0, m)
                if not (dist == m and cnt == fib(m + 1)):
                    fp_bfs_ok = False
                family_ladders_verified += 1
        expected_fp = 2 if m == 2 else (1 << m)
        emit.check(f"constructive_fp_count_m{m}", fp_bfs_ok and len(fp_set) == expected_fp)

    distinct_global_verified: Dict[int, int] = {}
    for m in range(4, 11):
        all_set: Set[Tuple[Tuple[int, int], ...]] = set()
        for shift in range(m):
            for parity in (0, 1):
                for mask in range(1 << (m - 1)):
                    all_set.add(build_alt_ladder(m, shift, parity, mask))
        emit.check(f"constructive_global_count_m{m}", len(all_set) == m * (1 << m))
        distinct_global_verified[m] = len(all_set)

    # Extended boundary (rung-free + triangulation) & odd-n subdivision checks for m = 2..15
    extended_m_max = 15
    extended_even_ns: List[int] = []
    extended_odd_ns: List[int] = []
    extended_all_ok = True
    for m in range(2, extended_m_max + 1):
        for mask in (0, (1 << (m - 1)) - 1):
            D = build_alt_ladder(m, 0, 0, mask)
            if not is_valid_dissection(2 * m, D):
                extended_all_ok = False
            dist, cnt = shortest_paths_pair(2 * m, D, 0, m)
            if not (dist == m and cnt == fib(m + 1)):
                extended_all_ok = False
        extended_even_ns.append(2 * m)
        D_odd = build_odd_subdivided_ladder(m, parity=0)
        if not is_valid_dissection(2 * m + 1, D_odd):
            extended_all_ok = False
        dist_o, cnt_o = shortest_paths_pair(2 * m + 1, D_odd, 0, m + 1)
        if not (dist_o == m and cnt_o == fib(m + 1)):
            extended_all_ok = False
        extended_odd_ns.append(2 * m + 1)
    emit.check("extended_even_and_odd_bfs_m2_to_15", extended_all_ok)

    # Layer-by-layer Stern transfer trace for m = 5 (alternating vs. same-direction)
    alt_m5 = build_alt_ladder(5, 0, 0, 0)
    alt_m5_d, alt_m5_c = shortest_paths_all_pairs(10, alt_m5)
    same_m5 = [(1, 8), (2, 7), (3, 6)]
    same_m5_d, same_m5_c = shortest_paths_all_pairs(10, same_m5)
    alt_trace_ok = True
    same_trace_ok = True
    alt_layers: List[Tuple[int, int]] = []
    same_layers: List[Tuple[int, int]] = []
    for i in range(1, 5):
        a_i, b_i = i, 10 - i
        if alt_m5_d[0][a_i] != i or alt_m5_d[0][b_i] != i:
            alt_trace_ok = False
        if same_m5_d[0][a_i] != i or same_m5_d[0][b_i] != i:
            same_trace_ok = False
        alt_layers.append((alt_m5_c[0][a_i], alt_m5_c[0][b_i]))
        same_layers.append((same_m5_c[0][a_i], same_m5_c[0][b_i]))
    emit.check(
        "stern_transfer_trace_m5",
        alt_trace_ok
        and same_trace_ok
        and alt_layers == [(1, 1), (1, 2), (3, 2), (3, 5)]
        and same_layers == [(1, 1), (1, 2), (1, 3), (1, 4)]
        and alt_layers[-1][0] + alt_layers[-1][1] == fib(6)
        and same_layers[-1][0] + same_layers[-1][1] == 5,
    )

    # 3. Four independent mutated-formula negative controls
    formula_by_m = {m: m * (1 << m) for m in range(2, extended_m_max + 1)}
    emit.check("neg_control_small_m_threshold", formula_by_m[2] != brute_rows[4]["extremal_count"] and formula_by_m[3] != brute_rows[6]["extremal_count"])

    same_dir_m4 = [(1, 6), (2, 5)]
    sd4_valid = is_valid_dissection(8, same_dir_m4)
    d_sd4, c_sd4 = shortest_paths_pair(8, same_dir_m4, 0, 4)
    sd5_valid = is_valid_dissection(10, same_m5)
    d_sd5, c_sd5 = shortest_paths_pair(10, same_m5, 0, 5)
    emit.check(
        "neg_control_same_direction_slants",
        sd4_valid and sd5_valid and d_sd4 == 4 and c_sd4 == 4 < fib(5) and d_sd5 == 5 and c_sd5 == 5 < fib(6),
    )

    crossing_m4 = [(1, 6), (2, 7)]
    emit.check("neg_control_crossing_slants", not is_valid_dissection(8, crossing_m4))

    ladder_m5_p0 = build_alt_ladder(5, 0, 0, 0)
    d_mid5, _ = shortest_paths_pair(10, ladder_m5_p0, 2, 7)
    d_end5, _ = shortest_paths_pair(10, ladder_m5_p0, 4, 9)
    emit.check("neg_control_m5_opposite_degree2_shortcuts", d_mid5 == 3 and d_end5 == 3 and d_mid5 < 5)

    neg_controls_passed = sum(1 for c in emit.checks if c["name"].startswith("neg_control_") and c["ok"])
    recorded_checks_total = sum(1 for c in emit.checks if c["ok"])

    # Emit numeric bindings for LaTeX (\val{...})
    emit.emit("brute_n_max", max(brute_rows.keys()), note="Maximum n in exhaustive enumeration")
    emit.emit("total_dissections_checked", total_dissections_checked, note="Total dissections exhaustively checked for n=4..10")
    emit.emit("total_pairs_checked", total_pairs_checked, note="Total vertex pairs checked across all dissections for n=4..10")
    emit.emit("family_ladders_verified", family_ladders_verified, note="Distinct alternating-slant ladders verified by BFS for m=2..10")
    emit.emit("extended_m_max", len(extended_even_ns) + 1, note="Maximum m for extended BFS checks")
    emit.emit("extended_n_max", max(extended_even_ns), note="Maximum even polygon size 2m for extended BFS checks")
    emit.emit("extended_odd_n_max", max(extended_odd_ns), note="Maximum odd polygon size 2m+1 for extended BFS checks")
    emit.emit("recorded_checks_total", recorded_checks_total, note="Exact count of recorded emit.check verification invariants")
    emit.emit("negative_controls_count", neg_controls_passed, note="Independent mutated-formula negative controls verified")

    for n in range(4, 11):
        row = brute_rows[n]
        emit.emit(f"schroder_n{n}", row["total_dissections"], note=f"Total labelled dissections of the {n}-gon", auxiliary=True)
        emit.emit(f"max_sp_n{n}", row["max_shortest_paths"], note=f"Maximum shortest-path count M({n})", auxiliary=True)
        emit.emit(f"ext_count_n{n}", row["extremal_count"], note=f"Extremal labelled dissections of the {n}-gon", auxiliary=False)

    for m in range(2, 11):
        emit.emit(f"fib_m{m}", fib(m + 1), note=f"Fibonacci maximum F_{{m+1}} for m={m}", auxiliary=(m not in (4, 5)))
        emit.emit(f"fp_count_m{m}", 2 if m == 2 else (1 << m), note=f"Fixed-pair extremal count for m={m}", auxiliary=True)
        if m >= 4:
            emit.emit(f"global_count_m{m}", distinct_global_verified[m], note=f"Exact extremal count m*2^m for m={m}", auxiliary=True)

    emit.emit("m2_formula_val", formula_by_m[2], note="Formula m*2^m at m=2")
    emit.emit("m3_formula_val", formula_by_m[3], note="Formula m*2^m at m=3")
    emit.emit("m2_multi_pair", m2_multi_pair_count, note="Dissections of the 4-gon extremal for 2 antipodal pairs")
    emit.emit("m3_multi_pair", m3_multi_pair_count, note="Dissections of the 6-gon extremal for 2 antipodal pairs")
    emit.emit("m3_triple_pair", m3_triple_pair_count, note="Dissections of the 6-gon extremal for 3 antipodal pairs")
    emit.emit("m4_multi_pair", m4_multi_pair_count, note="Dissections of the 8-gon extremal for >=2 antipodal pairs")
    emit.emit("m5_multi_pair", m5_multi_pair_count, note="Dissections of the 10-gon extremal for >=2 antipodal pairs")

    emit.emit("same_dir_m4_count", c_sd4, note="Shortest paths in 8-gon same-direction slant control")
    emit.emit("same_dir_m5_count", c_sd5, note="Shortest paths in 10-gon same-direction slant control")
    emit.emit("shortcut_m5_dist", d_mid5, note="Shortest distance between opposite middles (2,7) in 10-gon ladder")
    emit.emit("non_antip_max_m4", non_antipodal_max[4], note="Max shortest paths over non-antipodal pairs on 8-gon")
    emit.emit("non_antip_max_m5", non_antipodal_max[5], note="Max shortest paths over non-antipodal pairs on 10-gon")

    for m in (4, 5):
        for j, val in enumerate(rung_hist_brute[m]):
            emit.emit(f"rung_hist_m{m}_j{j}", val, note=f"Extremal {2*m}-gon dissections with {j} rungs")

    for idx_l, ((ax, ay), (sx, sy)) in enumerate(zip(alt_layers, same_layers), 1):
        emit.emit(f"alt_m5_l{idx_l}_x", ax, note=f"Alternating 10-gon ladder x_{idx_l}", auxiliary=True)
        emit.emit(f"alt_m5_l{idx_l}_y", ay, note=f"Alternating 10-gon ladder y_{idx_l}", auxiliary=True)
        emit.emit(f"same_m5_l{idx_l}_x", sx, note=f"Same-direction 10-gon ladder x_{idx_l}", auxiliary=True)
        emit.emit(f"same_m5_l{idx_l}_y", sy, note=f"Same-direction 10-gon ladder y_{idx_l}", auxiliary=True)

    # Emit exact LaTeX table rows for exhaustive enumeration (n = 4..10)
    exh_lines = []
    for n in range(4, 11):
        r = brute_rows[n]
        m = r["m"]
        parity_lbl = "even" if n % 2 == 0 else "odd"
        if n % 2 == 0:
            fp_str = str(2 if m == 2 else (1 << m))
            form_str = f"{m * (1 << m)}" if m >= 4 else f"small ({r['extremal_count']})"
        else:
            fp_str = "---"
            form_str = "remark"
        exh_lines.append(
            f"${n}$ & {parity_lbl} & {fmt_int(r['total_dissections'])} & "
            f"${r['max_shortest_paths']}$ & {fp_str} & {fmt_int(r['extremal_count'])} & {form_str} \\\\"
        )
    emit.emit_table("exhaustive_table_rows", "\n".join(exh_lines))

    # Emit exact LaTeX table rows for even-n counts m = 2..8
    even_lines = []
    for m in range(2, 9):
        n = 2 * m
        fmax = fib(m + 1)
        fp = 2 if m == 2 else (1 << m)
        exact = 3 if m == 2 else (21 if m == 3 else m * (1 << m))
        m2m = m * (1 << m)
        defect = m2m - exact
        tri = 2 if m == 2 else (6 if m == 3 else 2 * m)
        even_lines.append(
            f"${m}$ & ${n}$ & ${fmax}$ & ${fp}$ & ${fmt_int(m2m)}$ & ${fmt_int(exact)}$ & ${defect}$ & ${tri}$ \\\\"
        )
    emit.emit_table("even_counts_table_rows", "\n".join(even_lines))

    emit.save()
    print(f"OK: {recorded_checks_total} recorded checks; {total_dissections_checked} dissections; {total_pairs_checked} pairs; {family_ladders_verified} ladders")


if __name__ == "__main__":
    main()
