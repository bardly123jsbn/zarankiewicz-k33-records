/-
  Standalone Zero-Import, Zero-Axiom Lean 4 Kernel Certificates for Five New
  Zarankiewicz Number Lower Bounds z(m, n; 3, 3) (K_{3,3}-free binary matrices).

  Author: Andrew Ramos (assisted by Antigravity / Gemini)
  Date: 15 December 2026

  Every theorem below proves BOTH:
    1. Exact edge count (number of 1-entries in the m x n binary matrix) = E
    2. Complete K_{3,3}-freeness: for ALL distinct rows r1 < r2 < r3 and ALL
       distinct columns c1 < c2 < c3, at least one of the 9 entries is false.

  Soundness of the fast kernel checker (`checkAllTriples`) is proved in full
  generality from first principles with ZERO imports, ZERO custom axioms,
  ZERO `sorry`, and ZERO `native_decide`.
-/

namespace ZarankiewiczK33

/-- An m x n binary matrix is K_{3,3}-free iff no 3 distinct rows and 3 distinct
    columns induce an all-true 3x3 submatrix. -/
def IsK33Free {m n : Nat} (M : Fin m → Fin n → Bool) : Prop :=
  ∀ r1 r2 r3 : Fin m, r1.val < r2.val → r2.val < r3.val →
  ∀ c1 c2 c3 : Fin n, c1.val < c2.val → c2.val < c3.val →
    ¬ (M r1 c1 = true ∧ M r1 c2 = true ∧ M r1 c3 = true ∧
       M r2 c1 = true ∧ M r2 c2 = true ∧ M r2 c3 = true ∧
       M r3 c1 = true ∧ M r3 c2 = true ∧ M r3 c3 = true)

/-- Count how many columns c < k are true in all three rows r1, r2, r3. -/
def commonCount {m n : Nat} (M : Fin m → Fin n → Bool) (r1 r2 r3 : Fin m) :
    (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
    let prev := commonCount M r1 r2 r3 k (Nat.le_of_succ_le hk)
    let c : Fin n := ⟨k, hk⟩
    if M r1 c && M r2 c && M r3 c then prev + 1 else prev

/-- Monotonicity of `commonCount`. -/
theorem commonCount_mono {m n : Nat} (M : Fin m → Fin n → Bool) (r1 r2 r3 : Fin m)
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ n) :
    commonCount M r1 r2 r3 a (Nat.le_trans hab hb) ≤ commonCount M r1 r2 r3 b hb := by
  induction b with
  | zero =>
    cases Nat.le_zero.mp hab
    exact Nat.le_refl _
  | succ k ih =>
    cases Nat.lt_or_eq_of_le hab with
    | inl hlt =>
      have hle : a ≤ k := Nat.le_of_lt_succ hlt
      have h1 := ih hle (Nat.le_of_succ_le hb)
      simp only [commonCount]
      split
      · exact Nat.le_succ_of_le h1
      · exact h1
    | inr heq =>
      subst heq
      exact Nat.le_refl _

/-- Strict increment of `commonCount` at a column where all three rows are true. -/
theorem commonCount_lt_of_true {m n : Nat} (M : Fin m → Fin n → Bool) (r1 r2 r3 : Fin m)
    (c : Fin n) (h1 : M r1 c = true) (h2 : M r2 c = true) (h3 : M r3 c = true) :
    commonCount M r1 r2 r3 c.val (Nat.le_of_lt c.isLt) <
      commonCount M r1 r2 r3 (c.val + 1) c.isLt := by
  simp only [commonCount]
  have hcond : (M r1 ⟨c.val, c.isLt⟩ && M r2 ⟨c.val, c.isLt⟩ && M r3 ⟨c.val, c.isLt⟩) = true := by
    simp [h1, h2, h3]
  rw [hcond]
  exact Nat.lt_succ_self _

/-- If `commonCount M r1 r2 r3 n ≤ 2`, there cannot be 3 distinct common columns c1 < c2 < c3. -/
theorem no_three_cols_of_commonCount_le_two {m n : Nat} (M : Fin m → Fin n → Bool)
    (r1 r2 r3 : Fin m) (hcnt : commonCount M r1 r2 r3 n (Nat.le_refl n) ≤ 2)
    (c1 c2 c3 : Fin n) (h12 : c1.val < c2.val) (h23 : c2.val < c3.val) :
    ¬ (M r1 c1 = true ∧ M r1 c2 = true ∧ M r1 c3 = true ∧
       M r2 c1 = true ∧ M r2 c2 = true ∧ M r2 c3 = true ∧
       M r3 c1 = true ∧ M r3 c2 = true ∧ M r3 c3 = true) := by
  intro ⟨a1, a2, a3, b1, b2, b3, d1, d2, d3⟩
  have s1 := commonCount_lt_of_true M r1 r2 r3 c1 a1 b1 d1
  have m12 := commonCount_mono M r1 r2 r3 (Nat.succ_le_of_lt h12) (Nat.le_of_lt c2.isLt)
  have s2 := commonCount_lt_of_true M r1 r2 r3 c2 a2 b2 d2
  have m23 := commonCount_mono M r1 r2 r3 (Nat.succ_le_of_lt h23) (Nat.le_of_lt c3.isLt)
  have s3 := commonCount_lt_of_true M r1 r2 r3 c3 a3 b3 d3
  have m3n := commonCount_mono M r1 r2 r3 c3.isLt (Nat.le_refl n)
  have hge3 : 3 ≤ commonCount M r1 r2 r3 n (Nat.le_refl n) := by
    have t1 : 1 ≤ commonCount M r1 r2 r3 (c1.val + 1) c1.isLt :=
      Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) s1)
    have t2 : 2 ≤ commonCount M r1 r2 r3 (c2.val + 1) c2.isLt :=
      Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans t1 m12) s2)
    have t3 : 3 ≤ commonCount M r1 r2 r3 (c3.val + 1) c3.isLt :=
      Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans t2 m23) s3)
    exact Nat.le_trans t3 m3n
  exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt hcnt (by decide : 2 < 3)) hge3

/-- Bitmask representation of an m x n binary matrix: `rowMask r` is a Nat whose c-th bit is M r c. -/
def matOfMasks {m n : Nat} (rowMask : Fin m → Nat) : Fin m → Fin n → Bool :=
  fun r c => (rowMask r &&& (1 <<< c.val)) != 0

/-- Exact row-weight sum over all rows and columns. -/
def rowWeight {m n : Nat} (M : Fin m → Fin n → Bool) (r : Fin m) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
    rowWeight M r k (Nat.le_of_succ_le hk) + (if M r ⟨k, hk⟩ then 1 else 0)

def edgeCountLoop {m n : Nat} (M : Fin m → Fin n → Bool) : (r : Nat) → r ≤ m → Nat
  | 0, _ => 0
  | r + 1, hr =>
    edgeCountLoop M r (Nat.le_of_succ_le hr) + rowWeight M ⟨r, hr⟩ n (Nat.le_refl n)

def edgeCount {m n : Nat} (M : Fin m → Fin n → Bool) : Nat :=
  edgeCountLoop M m (Nat.le_refl m)

/-- Exhaustive boolean check that `commonCount M r1 r2 r3 n ≤ 2` for all r1 < r2 < r3 < m. -/
def checkR3 {m n : Nat} (M : Fin m → Fin n → Bool) (r1 r2 : Fin m) : (k : Nat) → k ≤ m → Bool
  | 0, _ => true
  | k + 1, hk =>
    checkR3 M r1 r2 k (Nat.le_of_succ_le hk) &&
      (if r2.val < k then decide (commonCount M r1 r2 ⟨k, hk⟩ n (Nat.le_refl n) ≤ 2) else true)

def checkR2 {m n : Nat} (M : Fin m → Fin n → Bool) (r1 : Fin m) : (k : Nat) → k ≤ m → Bool
  | 0, _ => true
  | k + 1, hk =>
    checkR2 M r1 k (Nat.le_of_succ_le hk) &&
      (if r1.val < k then checkR3 M r1 ⟨k, hk⟩ m (Nat.le_refl m) else true)

def checkR1 {m n : Nat} (M : Fin m → Fin n → Bool) : (k : Nat) → k ≤ m → Bool
  | 0, _ => true
  | k + 1, hk =>
    checkR1 M k (Nat.le_of_succ_le hk) && checkR2 M ⟨k, hk⟩ m (Nat.le_refl m)

theorem checkR3_sound {m n : Nat} (M : Fin m → Fin n → Bool) (r1 r2 : Fin m)
    {k : Nat} (hk : k ≤ m) (h : checkR3 M r1 r2 k hk = true)
    (r3 : Fin m) (hr3k : r3.val < k) (h23 : r2.val < r3.val) :
    commonCount M r1 r2 r3 n (Nat.le_refl n) ≤ 2 := by
  induction k with
  | zero => exact absurd hr3k (Nat.not_lt_zero _)
  | succ j ih =>
    simp only [checkR3, Bool.and_eq_true] at h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr3k) with
    | inl hlt => exact ih (Nat.le_of_succ_le hk) h.1 hlt
    | inr heq =>
      have h2 := h.2
      have hr3eq : r3 = ⟨j, hk⟩ := Fin.ext heq
      rw [hr3eq] at h23 ⊢
      simp [h23] at h2
      exact h2

theorem checkR2_sound {m n : Nat} (M : Fin m → Fin n → Bool) (r1 : Fin m)
    {k : Nat} (hk : k ≤ m) (h : checkR2 M r1 k hk = true)
    (r2 : Fin m) (hr2k : r2.val < k) (h12 : r1.val < r2.val) :
    checkR3 M r1 r2 m (Nat.le_refl m) = true := by
  induction k with
  | zero => exact absurd hr2k (Nat.not_lt_zero _)
  | succ j ih =>
    simp only [checkR2, Bool.and_eq_true] at h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr2k) with
    | inl hlt => exact ih (Nat.le_of_succ_le hk) h.1 hlt
    | inr heq =>
      have h2 := h.2
      have hr2eq : r2 = ⟨j, hk⟩ := Fin.ext heq
      rw [hr2eq] at h12 ⊢
      simp [h12] at h2
      exact h2

theorem checkR1_sound {m n : Nat} (M : Fin m → Fin n → Bool)
    {k : Nat} (hk : k ≤ m) (h : checkR1 M k hk = true)
    (r1 : Fin m) (hr1k : r1.val < k) :
    checkR2 M r1 m (Nat.le_refl m) = true := by
  induction k with
  | zero => exact absurd hr1k (Nat.not_lt_zero _)
  | succ j ih =>
    simp only [checkR1, Bool.and_eq_true] at h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr1k) with
    | inl hlt => exact ih (Nat.le_of_succ_le hk) h.1 hlt
    | inr heq =>
      have hr1eq : r1 = ⟨j, hk⟩ := Fin.ext heq
      rw [hr1eq]
      exact h.2

/-- Master soundness theorem: `checkR1 M m = true` implies `IsK33Free M`. -/
theorem isK33Free_of_checkR1 {m n : Nat} (M : Fin m → Fin n → Bool)
    (h : checkR1 M m (Nat.le_refl m) = true) : IsK33Free M := by
  intro r1 r2 r3 h12 h23 c1 c2 c3 hc12 hc23
  have hr2 := checkR1_sound M (Nat.le_refl m) h r1 r1.isLt
  have hr3 := checkR2_sound M r1 (Nat.le_refl m) hr2 r2 r2.isLt h12
  have hcnt := checkR3_sound M r1 r2 (Nat.le_refl m) hr3 r3 r3.isLt h23
  exact no_three_cols_of_commonCount_le_two M r1 r2 r3 hcnt c1 c2 c3 hc12 hc23


-- ============================================================================
-- Witness: z(13, 19; 3, 3) >= 119
-- ============================================================================
def masks_z_13_19_ge_119 : Fin 13 → Nat
  | ⟨0, _⟩ => 35804
  | ⟨1, _⟩ => 230770
  | ⟨2, _⟩ => 437269
  | ⟨3, _⟩ => 394926
  | ⟨4, _⟩ => 16154
  | ⟨5, _⟩ => 415955
  | ⟨6, _⟩ => 41147
  | ⟨7, _⟩ => 337353
  | ⟨8, _⟩ => 438888
  | ⟨9, _⟩ => 76391
  | ⟨10, _⟩ => 250127
  | ⟨11, _⟩ => 106145
  | ⟨12, _⟩ => 356788
  | _ => 0

def mat_z_13_19_ge_119 : Fin 13 → Fin 19 → Bool :=
  matOfMasks masks_z_13_19_ge_119

theorem z_13_19_ge_119 :
    edgeCount mat_z_13_19_ge_119 = 119 ∧ IsK33Free mat_z_13_19_ge_119 :=
  ⟨by decide +kernel, isK33Free_of_checkR1 mat_z_13_19_ge_119 (by decide +kernel)⟩

#print axioms z_13_19_ge_119

-- ============================================================================
-- Witness: z(14, 19; 3, 3) >= 127
-- ============================================================================
def masks_z_14_19_ge_127 : Fin 14 → Nat
  | ⟨0, _⟩ => 243785
  | ⟨1, _⟩ => 87784
  | ⟨2, _⟩ => 175776
  | ⟨3, _⟩ => 203572
  | ⟨4, _⟩ => 107932
  | ⟨5, _⟩ => 169318
  | ⟨6, _⟩ => 205042
  | ⟨7, _⟩ => 317624
  | ⟨8, _⟩ => 57973
  | ⟨9, _⟩ => 273358
  | ⟨10, _⟩ => 508551
  | ⟨11, _⟩ => 150993
  | ⟨12, _⟩ => 355619
  | ⟨13, _⟩ => 407065
  | _ => 0

def mat_z_14_19_ge_127 : Fin 14 → Fin 19 → Bool :=
  matOfMasks masks_z_14_19_ge_127

theorem z_14_19_ge_127 :
    edgeCount mat_z_14_19_ge_127 = 127 ∧ IsK33Free mat_z_14_19_ge_127 :=
  ⟨by decide +kernel, isK33Free_of_checkR1 mat_z_14_19_ge_127 (by decide +kernel)⟩

#print axioms z_14_19_ge_127

-- ============================================================================
-- Witness: z(14, 20; 3, 3) >= 131
-- ============================================================================
def masks_z_14_20_ge_131 : Fin 14 → Nat
  | ⟨0, _⟩ => 820200
  | ⟨1, _⟩ => 273884
  | ⟨2, _⟩ => 985877
  | ⟨3, _⟩ => 102647
  | ⟨4, _⟩ => 501025
  | ⟨5, _⟩ => 599747
  | ⟨6, _⟩ => 588043
  | ⟨7, _⟩ => 291429
  | ⟨8, _⟩ => 572976
  | ⟨9, _⟩ => 18235
  | ⟨10, _⟩ => 451218
  | ⟨11, _⟩ => 249420
  | ⟨12, _⟩ => 937122
  | ⟨13, _⟩ => 745592
  | _ => 0

def mat_z_14_20_ge_131 : Fin 14 → Fin 20 → Bool :=
  matOfMasks masks_z_14_20_ge_131

theorem z_14_20_ge_131 :
    edgeCount mat_z_14_20_ge_131 = 131 ∧ IsK33Free mat_z_14_20_ge_131 :=
  ⟨by decide +kernel, isK33Free_of_checkR1 mat_z_14_20_ge_131 (by decide +kernel)⟩

#print axioms z_14_20_ge_131

-- ============================================================================
-- Witness: z(16, 18; 3, 3) >= 137
-- ============================================================================
def masks_z_16_18_ge_137 : Fin 16 → Nat
  | ⟨0, _⟩ => 17657
  | ⟨1, _⟩ => 30807
  | ⟨2, _⟩ => 233675
  | ⟨3, _⟩ => 185650
  | ⟨4, _⟩ => 119404
  | ⟨5, _⟩ => 38805
  | ⟨6, _⟩ => 192009
  | ⟨7, _⟩ => 44206
  | ⟨8, _⟩ => 74299
  | ⟨9, _⟩ => 146160
  | ⟨10, _⟩ => 92098
  | ⟨11, _⟩ => 148135
  | ⟨12, _⟩ => 200037
  | ⟨13, _⟩ => 132702
  | ⟨14, _⟩ => 72449
  | ⟨15, _⟩ => 221596
  | _ => 0

def mat_z_16_18_ge_137 : Fin 16 → Fin 18 → Bool :=
  matOfMasks masks_z_16_18_ge_137

theorem z_16_18_ge_137 :
    edgeCount mat_z_16_18_ge_137 = 137 ∧ IsK33Free mat_z_16_18_ge_137 :=
  ⟨by decide +kernel, isK33Free_of_checkR1 mat_z_16_18_ge_137 (by decide +kernel)⟩

#print axioms z_16_18_ge_137

-- ============================================================================
-- Witness: z(16, 19; 3, 3) >= 141
-- ============================================================================
def masks_z_16_19_ge_141 : Fin 16 → Nat
  | ⟨0, _⟩ => 43733
  | ⟨1, _⟩ => 289547
  | ⟨2, _⟩ => 268114
  | ⟨3, _⟩ => 154713
  | ⟨4, _⟩ => 83123
  | ⟨5, _⟩ => 279036
  | ⟨6, _⟩ => 103225
  | ⟨7, _⟩ => 406949
  | ⟨8, _⟩ => 255840
  | ⟨9, _⟩ => 348865
  | ⟨10, _⟩ => 166275
  | ⟨11, _⟩ => 460440
  | ⟨12, _⟩ => 54926
  | ⟨13, _⟩ => 361551
  | ⟨14, _⟩ => 522260
  | ⟨15, _⟩ => 80106
  | _ => 0

def mat_z_16_19_ge_141 : Fin 16 → Fin 19 → Bool :=
  matOfMasks masks_z_16_19_ge_141

theorem z_16_19_ge_141 :
    edgeCount mat_z_16_19_ge_141 = 141 ∧ IsK33Free mat_z_16_19_ge_141 :=
  ⟨by decide +kernel, isK33Free_of_checkR1 mat_z_16_19_ge_141 (by decide +kernel)⟩

#print axioms z_16_19_ge_141


end ZarankiewiczK33
