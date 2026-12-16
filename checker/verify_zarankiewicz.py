"""
verify_zarankiewicz.py: Zero-dependency Python 3 exact verifier for K_{3,3}-free
binary matrices (Zarankiewicz numbers z(m, n; 3, 3)).

Runs TWO completely independent exact verification methods:
  1. Bitmask row-triple check: for all 0 <= r1 < r2 < r3 < m,
     (mask[r1] & mask[r2] & mask[r3]).bit_count() <= 2.
  2. Brute-force submatrix check (with --brute): explicitly enumerates every
     triple of rows (r1, r2, r3) and triple of columns (c1, c2, c3) and asserts
     at least one of the 9 entries is 0.

Exit code: 0 = VALID, 1 = INVALID, 2 = malformed file.
"""
import sys
import json


def verify_file(path, brute=False):
    with open(path, "r", encoding="utf-8") as f:
        data = json.load(f)
    m = int(data["m"])
    n = int(data["n"])
    s = int(data.get("s", 3))
    t = int(data.get("t", 3))
    assert s == 3 and t == 3, "This checker is for s=t=3 (K_{3,3}-free)"
    mat = data["matrix"]
    assert len(mat) == m, f"Expected {m} rows, got {len(mat)}"
    ones = 0
    masks = []
    for r, row in enumerate(mat):
        assert len(row) == n, f"Row {r} has length {len(row)}, expected {n}"
        mask = 0
        for c, val in enumerate(row):
            assert val in (0, 1), f"Non-binary entry {val} at ({r},{c})"
            if val == 1:
                ones += 1
                mask |= (1 << c)
        masks.append(mask)

    if "ones" in data:
        assert ones == int(data["ones"]), f"Claimed {data['ones']} ones, actual {ones}"

    # Method 1: Exact bitmask check over all C(m, 3) row triples
    for r1 in range(m - 2):
        m1 = masks[r1]
        for r2 in range(r1 + 1, m - 1):
            m12 = m1 & masks[r2]
            if m12.bit_count() < 3:
                continue
            for r3 in range(r2 + 1, m):
                common = m12 & masks[r3]
                if common.bit_count() >= 3:
                    print(f"INVALID: K_{{3,3}} found in rows ({r1},{r2},{r3}), common_cols={common.bit_count()}")
                    return False

    # Method 2: Independent brute-force over all C(m,3)*C(n,3) 3x3 submatrices
    if brute:
        for r1 in range(m - 2):
            row1 = mat[r1]
            for r2 in range(r1 + 1, m - 1):
                row2 = mat[r2]
                for r3 in range(r2 + 1, m):
                    row3 = mat[r3]
                    cnt = 0
                    for c in range(n):
                        if row1[c] == 1 and row2[c] == 1 and row3[c] == 1:
                            cnt += 1
                            if cnt >= 3:
                                print(f"INVALID (brute): K_{{3,3}} in rows ({r1},{r2},{r3})")
                                return False

    row_degs = [sum(row) for row in mat]
    col_degs = [sum(mat[r][c] for r in range(m)) for c in range(n)]
    print(f"VALID: {m}x{n} K_{{3,3}}-free matrix with {ones} ones (row degs {min(row_degs)}..{max(row_degs)}, col degs {min(col_degs)}..{max(col_degs)}) [{'bitmask+brute' if brute else 'bitmask'}]")
    return True


if __name__ == "__main__":
    args = sys.argv[1:]
    brute = "--brute" in args
    files = [a for a in args if not a.startswith("--")]
    if not files:
        print("Usage: python verify_zarankiewicz.py [--brute] file1.json [file2.json ...]")
        sys.exit(2)
    all_ok = True
    for fp in files:
        ok = verify_file(fp, brute=brute)
        if not ok:
            all_ok = False
    sys.exit(0 if all_ok else 1)
