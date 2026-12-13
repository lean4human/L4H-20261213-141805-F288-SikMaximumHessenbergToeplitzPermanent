import Target

open scoped BigOperators

def toeplitzWeightSeries (w : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else w (n - 1)

noncomputable def toeplitzReciprocal (w : ℕ → ℚ) : PowerSeries ℚ :=
  (1 - toeplitzWeightSeries w)⁻¹

theorem toeplitzWeightSeries.coeff_zero (w : ℕ → ℚ) :
    PowerSeries.coeff 0 (toeplitzWeightSeries w) = 0 := by
  simp [toeplitzWeightSeries]

theorem toeplitzWeightSeries.coeff_succ (w : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (toeplitzWeightSeries w) = w n := by
  simp [toeplitzWeightSeries]

theorem toeplitzReciprocal.denominator_constant (w : ℕ → ℚ) :
    PowerSeries.constantCoeff (1 - toeplitzWeightSeries w) = 1 := by
  have hw : PowerSeries.constantCoeff (toeplitzWeightSeries w) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact toeplitzWeightSeries.coeff_zero w
  simp [hw]

theorem toeplitzReciprocal.mul_denominator (w : ℕ → ℚ) :
    (1 - toeplitzWeightSeries w) * toeplitzReciprocal w = 1 := by
  apply PowerSeries.mul_inv_cancel
  rw [toeplitzReciprocal.denominator_constant]
  norm_num

theorem toeplitzReciprocal.coeff_zero (w : ℕ → ℚ) :
    PowerSeries.coeff 0 (toeplitzReciprocal w) = 1 := by
  simp [toeplitzReciprocal, PowerSeries.coeff_zero_eq_constantCoeff,
    toeplitzReciprocal.denominator_constant]

theorem toeplitzReciprocal.recurrence (w : ℕ → ℚ) :
    toeplitzReciprocal w = 1 + toeplitzWeightSeries w * toeplitzReciprocal w := by
  have h := toeplitzReciprocal.mul_denominator w
  rw [sub_mul, one_mul] at h
  rw [← h]
  noncomm_ring

theorem toeplitzReciprocal.sub_eq (w v : ℕ → ℚ) :
    toeplitzReciprocal w - toeplitzReciprocal v =
      (toeplitzWeightSeries w - toeplitzWeightSeries v) *
        (toeplitzReciprocal w * toeplitzReciprocal v) := by
  calc
    _ = ((1 - toeplitzWeightSeries v) * toeplitzReciprocal v) * toeplitzReciprocal w -
        ((1 - toeplitzWeightSeries w) * toeplitzReciprocal w) * toeplitzReciprocal v := by
          rw [toeplitzReciprocal.mul_denominator, toeplitzReciprocal.mul_denominator]
          simp
    _ = _ := by ring

theorem toeplitzReciprocal.prefix_dominance (n : ℕ) (w v : ℕ → ℚ)
    (g : ℕ → ℚ) (hprefix : ∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, (w i - v i))
    (hnonneg : ∀ i < n, 0 ≤ g i)
    (hmono : ∀ i, i + 1 < n → g (n - 2 - i) ≤ g (n - 1 - i)) :
    0 ≤ ∑ i ∈ Finset.range n, (w i - v i) * g (n - 1 - i) := by
  simp only [← smul_eq_mul]
  rw [Finset.sum_range_by_parts']
  by_cases hn : n = 0
  · subst n
    simp
  · have hu : n - 1 - (n - 1) < n := by omega
    have hstart := mul_nonneg (hprefix n (le_refl n)) (hnonneg _ hu)
    have hend : (∑ i ∈ Finset.range (n - 1),
        (∑ j ∈ Finset.range (i + 1), (w j - v j)) •
          (g (n - 1 - (i + 1)) - g (n - 1 - i))) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [smul_eq_mul]
      apply mul_nonpos_of_nonneg_of_nonpos (hprefix _ (by omega))
      apply sub_nonpos.mpr
      rw [show n - 1 - (i + 1) = n - 2 - i by omega]
      exact hmono i (by omega)
    exact sub_nonneg.mpr (le_trans hend hstart)

theorem toeplitzReciprocal.comparison_constants :
    let q : ℚ := 9 / 10
    2 < 1 / 2 + ∑ k ∈ Finset.range 10, q * (1 + q)^k / 2^(k + 2) ∧
      1 < ∑ j ∈ Finset.range 11,
        ((101 - (j + 2) : ℚ) / 101) * (j + 1) * (100 / 101)^j * (2 / 5)^(j + 1) := by
  norm_num [Finset.sum_range_succ]

theorem toeplitzWeightSeries.coeff_mul_succ (w : ℕ → ℚ) (f : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (toeplitzWeightSeries w * f) =
      ∑ i ∈ Finset.range (m + 1), w i * PowerSeries.coeff (m - i) f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
  simp [toeplitzWeightSeries.coeff_zero, toeplitzWeightSeries.coeff_succ]

theorem toeplitzReciprocal.coeff_succ (w : ℕ → ℚ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (toeplitzReciprocal w) =
      ∑ i ∈ Finset.range (m + 1),
        w i * PowerSeries.coeff (m - i) (toeplitzReciprocal w) := by
  conv_lhs => rw [toeplitzReciprocal.recurrence]
  rw [map_add, PowerSeries.coeff_one]
  simp [toeplitzWeightSeries.coeff_mul_succ]

theorem toeplitzReciprocal.coeff_nonneg (w : ℕ → ℚ) (m : ℕ)
    (hw : ∀ i < m, 0 ≤ w i) :
    0 ≤ PowerSeries.coeff m (toeplitzReciprocal w) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [toeplitzReciprocal.coeff_zero]
    | succ m =>
      rw [toeplitzReciprocal.coeff_succ]
      apply Finset.sum_nonneg
      intro i hi
      have h := Finset.mem_range.mp hi
      exact mul_nonneg (hw i h) (ih _ (by omega) (fun j hj => hw j (by omega)))

theorem toeplitzReciprocal.coeff_mono_weights (w v : ℕ → ℚ) (m : ℕ)
    (hw : ∀ i < m, 0 ≤ w i) (hwv : ∀ i < m, w i ≤ v i) :
    PowerSeries.coeff m (toeplitzReciprocal w) ≤ PowerSeries.coeff m (toeplitzReciprocal v) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [toeplitzReciprocal.coeff_zero]
    | succ m =>
      rw [toeplitzReciprocal.coeff_succ, toeplitzReciprocal.coeff_succ]
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_range.mp hi
      apply mul_le_mul (hwv i h)
      · exact ih _ (by omega) (fun j hj => hw j (by omega)) (fun j hj => hwv j (by omega))
      · exact toeplitzReciprocal.coeff_nonneg _ _ (fun j hj => hw j (by omega))
      · exact (hw i h).trans (hwv i h)

theorem toeplitzReciprocal.coeff_sub_succ (w v : ℕ → ℚ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (toeplitzReciprocal w) -
      PowerSeries.coeff (m + 1) (toeplitzReciprocal v) =
        ∑ i ∈ Finset.range (m + 1),
          (w i - v i) * PowerSeries.coeff (m - i) (toeplitzReciprocal w * toeplitzReciprocal v) := by
  have difference : toeplitzWeightSeries w - toeplitzWeightSeries v =
        toeplitzWeightSeries (fun i => w i - v i) := by
    ext i
    cases i with
    | zero =>
        rw [map_sub, toeplitzWeightSeries.coeff_zero, toeplitzWeightSeries.coeff_zero,
          toeplitzWeightSeries.coeff_zero, sub_self]
    | succ i =>
        rw [map_sub, toeplitzWeightSeries.coeff_succ, toeplitzWeightSeries.coeff_succ,
          toeplitzWeightSeries.coeff_succ]
  rw [← map_sub, toeplitzReciprocal.sub_eq, difference, toeplitzWeightSeries.coeff_mul_succ]

theorem hessenbergPermanent.expand_column_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (matrix : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    matrix.permanent = ∑ row : Fin (n + 2),
      matrix row 0 * (matrix.submatrix row.succAbove Fin.succ).permanent := by
  classical
  unfold Matrix.permanent
  calc
    _ = ∑ p : Fin (n + 2) × Equiv.Perm (Fin (n + 1)),
        ∏ i, matrix (Equiv.Perm.decomposeFin'.symm p i) i := by
          exact (Equiv.Perm.decomposeFin'.symm.sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin'_symm,
        Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ,
        Matrix.submatrix_apply, Finset.mul_sum]

/-- The entries in the surviving first row use the additional column offset. -/
def hessenbergPermanent.shifted {R : Type*} [Zero R] (lower : R) (diag : ℕ → R)
    (offset order : ℕ) : Matrix (Fin order) (Fin order) R :=
  fun row col =>
    if row.val = 0 then diag (offset + col.val)
    else if row.val = col.val + 1 then lower
    else if row.val ≤ col.val then diag (col.val - row.val)
    else 0

theorem hessenbergPermanent.shifted_succ_succ {R : Type*} [Zero R]
    (lower : R) (diag : ℕ → R) (offset order : ℕ) (row col : Fin order) :
    hessenbergPermanent.shifted lower diag offset (order + 1) row.succ col.succ =
      hessenbergPermanent.shifted lower diag 0 order row col := by
  by_cases hz : row.val = 0 <;> simp [hessenbergPermanent.shifted, hz]

theorem hessenbergPermanent.shifted_minor_zero {R : Type*} [Zero R]
    (lower : R) (diag : ℕ → R) (offset order : ℕ) :
    (hessenbergPermanent.shifted lower diag offset (order + 2)).submatrix
      (0 : Fin (order + 2)).succAbove Fin.succ =
      hessenbergPermanent.shifted lower diag 0 (order + 1) := by
  ext row col
  rw [Matrix.submatrix_apply, Fin.succAbove_zero]
  exact hessenbergPermanent.shifted_succ_succ lower diag offset (order + 1) row col

theorem hessenbergPermanent.shifted_minor_one {R : Type*} [Zero R]
    (lower : R) (diag : ℕ → R) (offset order : ℕ) :
    (hessenbergPermanent.shifted lower diag offset (order + 2)).submatrix
      (1 : Fin (order + 2)).succAbove Fin.succ =
      hessenbergPermanent.shifted lower diag (offset + 1) (order + 1) := by
  ext row col
  rw [Matrix.submatrix_apply]
  by_cases h : row.val = 0
  · have hc : row.castSucc < (1 : Fin (order + 2)) := by
      change row.val < 1
      omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hc]
    simp [hessenbergPermanent.shifted, h, Nat.add_comm, Nat.add_left_comm]
  · have hc : (1 : Fin (order + 2)) ≤ row.castSucc := by
      change 1 ≤ row.val
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hc,
      hessenbergPermanent.shifted_succ_succ lower diag offset (order + 1) row col]
    simp [hessenbergPermanent.shifted, h]

theorem hessenbergPermanent.shifted_permanent_succ_succ {R : Type*} [CommSemiring R]
    (lower : R) (diag : ℕ → R) (offset order : ℕ) :
    (hessenbergPermanent.shifted lower diag offset (order + 2)).permanent =
      diag offset * (hessenbergPermanent.shifted lower diag 0 (order + 1)).permanent +
        lower * (hessenbergPermanent.shifted lower diag (offset + 1) (order + 1)).permanent := by
  rw [hessenbergPermanent.expand_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  rw [Fin.succ_zero_eq_one, hessenbergPermanent.shifted_minor_zero,
    hessenbergPermanent.shifted_minor_one]
  simp [hessenbergPermanent.shifted]

theorem hessenbergPermanent.shifted_permanent_sum {R : Type*} [CommSemiring R]
    (lower : R) (diag : ℕ → R) (offset m : ℕ) :
    (hessenbergPermanent.shifted lower diag offset (m + 1)).permanent =
      ∑ i ∈ Finset.range (m + 1),
        lower ^ i * diag (offset + i) *
          (hessenbergPermanent.shifted lower diag 0 (m - i)).permanent := by
  induction m generalizing offset with
  | zero =>
      haveI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      rw [Matrix.permanent_eq_elem_of_subsingleton _ 0]
      simp [hessenbergPermanent.shifted, Matrix.permanent_isEmpty]
  | succ m ih =>
      rw [hessenbergPermanent.shifted_permanent_succ_succ]
      conv_rhs => rw [Finset.sum_range_succ']
      rw [ih (offset + 1), Finset.mul_sum]
      simp only [pow_zero, one_mul, Nat.add_zero, Nat.sub_zero, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [show m + 1 - (i + 1) = m - i by omega]
      rw [show offset + (i + 1) = offset + 1 + i by omega]
      rw [pow_succ']
      ac_rfl

theorem hessenbergPermanent.coeff_eq_scaled_permanent (lower scale : ℚ) (hscale : scale ≠ 0)
    (diag : ℕ → ℚ) (m : ℕ) :
    PowerSeries.coeff m (toeplitzReciprocal (fun i => lower ^ i * diag i / scale ^ (i + 1))) =
      (hessenbergPermanent.shifted lower diag 0 m).permanent / scale ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [toeplitzReciprocal.coeff_zero, Matrix.permanent_isEmpty]
    | succ m =>
      rw [toeplitzReciprocal.coeff_succ, hessenbergPermanent.shifted_permanent_sum,
        Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      have hib := Finset.mem_range.mp hi
      rw [ih (m - i) (by omega), div_mul_div_comm, ← pow_add]
      rw [show i + 1 + (m - i) = m + 1 by omega, Nat.zero_add]

def hessenbergPermanent.diagonals {n : ℕ} (order : Equiv.Perm (Fin (n + 1))) (i : ℕ) : ℕ :=
  if hi : i + 1 < n + 1 then (order ⟨i + 1, hi⟩).val + 1 else 0

theorem hessenbergPermanent.matrix_eq_shifted {n : ℕ} (order : Equiv.Perm (Fin (n + 1))) :
    hessenbergToeplitzMatrix order =
      hessenbergPermanent.shifted ((order 0).val + 1) (hessenbergPermanent.diagonals order) 0 n := by
  ext row col
  by_cases hrow : row.val = 0
  · have hcol := col.isLt
    have hc : row.val ≤ col.val + 1 := by omega
    simp [hessenbergToeplitzMatrix, hessenbergPermanent.shifted,
      hessenbergPermanent.diagonals, hrow, hc, hcol]
  · by_cases hbelow : row.val = col.val + 1
    · have hc : row.val ≤ col.val + 1 := by omega
      simp [hessenbergToeplitzMatrix, hessenbergPermanent.shifted, hrow, hbelow, hc]
    · by_cases hup : row.val ≤ col.val
      · have hc : row.val ≤ col.val + 1 := by omega
        have hslot : col.val - row.val + 1 < n + 1 := by have := col.isLt; omega
        have hindex : col.val + 1 - row.val = col.val - row.val + 1 := by omega
        simp [hessenbergToeplitzMatrix, hessenbergPermanent.shifted, hessenbergPermanent.diagonals,
          hrow, hbelow, hup, hc, hslot, hindex]
      · have hc : ¬ row.val ≤ col.val + 1 := by omega
        simp [hessenbergToeplitzMatrix, hessenbergPermanent.shifted, hrow, hbelow, hup, hc]

theorem hessenbergPermanent.cast_shifted (lower : ℕ) (diag : ℕ → ℕ) (m : ℕ) :
    ((hessenbergPermanent.shifted lower diag 0 m).permanent : ℚ) =
      (hessenbergPermanent.shifted (lower : ℚ) (fun i => (diag i : ℚ)) 0 m).permanent := by
  simp only [Matrix.permanent, Nat.cast_sum, Nat.cast_prod]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.prod_congr rfl
  intro i _
  unfold hessenbergPermanent.shifted
  split_ifs <;> simp

theorem hessenbergPermanent.coeff_div_lower (lower : ℕ) (hl : 0 < lower) (diag : ℕ → ℕ) (m : ℕ) :
    PowerSeries.coeff m (toeplitzReciprocal (fun i => (diag i : ℚ) / lower)) =
      ((hessenbergPermanent.shifted lower diag 0 m).permanent : ℚ) / (lower : ℚ)^m := by
  have hne : (lower : ℚ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [hessenbergPermanent.cast_shifted, ← hessenbergPermanent.coeff_eq_scaled_permanent _ _ hne]
  congr 2
  ext i
  rw [pow_succ]
  field_simp

def toeplitzPermanentValues (lower : ℕ) (diag : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [1]
  | m + 1 =>
    let previous := toeplitzPermanentValues lower diag m
    let value := (List.range (m + 1)).map fun i => lower ^ i * diag i * previous[i]!
    value.sum :: previous

def toeplitzTopCandidate (n : ℕ) : ℕ :=
  (toeplitzPermanentValues (n + 1) (fun i => n - i) n).head!

def toeplitzSecondCandidate (n : ℕ) : ℕ :=
  (toeplitzPermanentValues n (fun i => if i = 0 then n + 1 else n - i) n).head!

theorem hessenbergPermanent.sum_list_range (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem hessenbergPermanent.table_get (lower : ℕ) (diag : ℕ → ℕ) (m i : ℕ)
    (hi : i ≤ m) :
    (toeplitzPermanentValues lower diag m)[i]! =
      (hessenbergPermanent.shifted lower diag 0 (m - i)).permanent := by
  induction m generalizing i with
  | zero =>
      have h : i = 0 := by omega
      subst i
      simp [toeplitzPermanentValues, Matrix.permanent_isEmpty]
  | succ m ih =>
      cases i with
      | zero =>
          rw [toeplitzPermanentValues, List.getElem!_cons_zero, Nat.sub_zero,
            hessenbergPermanent.shifted_permanent_sum, hessenbergPermanent.sum_list_range]
          apply Finset.sum_congr rfl
          intro i hi
          have hib := Finset.mem_range.mp hi
          rw [ih i (by omega), Nat.zero_add]
      | succ i =>
          rw [toeplitzPermanentValues, List.getElem!_cons_succ, Nat.succ_sub_succ_eq_sub]
          exact ih i (by omega)

theorem hessenbergPermanent.table_head (lower : ℕ) (diag : ℕ → ℕ) (m : ℕ) :
    (toeplitzPermanentValues lower diag m).head! =
      (hessenbergPermanent.shifted lower diag 0 m).permanent := by
  simpa only [List.head!_eq_getElem!, Nat.sub_zero] using
    hessenbergPermanent.table_get lower diag m 0 (Nat.zero_le m)

theorem hessenbergPermanent.finite_comparison_split_one (n : ℕ)
    (hn : 7 ≤ n) (hm : n < 20) :
    toeplitzSecondCandidate n ≤ toeplitzTopCandidate n := by
  interval_cases n <;> decide +kernel

theorem hessenbergPermanent.finite_comparison_20 (n : ℕ)
    (hn : 20 ≤ n) (hm : n < 30) :
    toeplitzSecondCandidate n ≤ toeplitzTopCandidate n := by
  interval_cases n <;> decide +kernel

theorem hessenbergPermanent.finite_comparison_30 (n : ℕ)
    (hn : 30 ≤ n) (hm : n < 40) :
    toeplitzSecondCandidate n ≤ toeplitzTopCandidate n := by
  interval_cases n <;> decide +kernel

theorem hessenbergPermanent.finite_comparison_40 (n : ℕ)
    (hn : 40 ≤ n) (hm : n < 50) :
    toeplitzSecondCandidate n ≤ toeplitzTopCandidate n := by
  interval_cases n <;> decide +kernel

theorem hessenbergPermanent.finite_comparison_50 (n : ℕ)
    (hn : 50 ≤ n) (hm : n < 60) :
    toeplitzSecondCandidate n ≤ toeplitzTopCandidate n := by
  interval_cases n <;> decide +kernel

theorem hessenbergPermanent.finite_comparison_60 (n : ℕ)
    (hn : 60 ≤ n) (hm : n < 70) :
    toeplitzSecondCandidate n ≤ toeplitzTopCandidate n := by
  interval_cases n <;> decide +kernel

theorem hessenbergPermanent.finite_comparison_70 (n : ℕ)
    (hn : 70 ≤ n) (hm : n < 80) :
    toeplitzSecondCandidate n ≤ toeplitzTopCandidate n := by
  interval_cases n <;> decide +kernel

theorem hessenbergPermanent.finite_comparison_80 (n : ℕ)
    (hn : 80 ≤ n) (hm : n < 90) :
    toeplitzSecondCandidate n ≤ toeplitzTopCandidate n := by
  interval_cases n <;> decide +kernel

theorem hessenbergPermanent.finite_comparison_90 (n : ℕ)
    (hn : 90 ≤ n) (hm : n < 100) :
    toeplitzSecondCandidate n ≤ toeplitzTopCandidate n := by
  interval_cases n <;> decide +kernel

theorem hessenbergPermanent.finite_comparison (n : ℕ)
    (hn : 7 ≤ n) (hm : n < 100) :
    toeplitzSecondCandidate n ≤ toeplitzTopCandidate n := by
  by_cases h20 : n < 20
  · exact hessenbergPermanent.finite_comparison_split_one n hn h20
  by_cases h30 : n < 30
  · exact hessenbergPermanent.finite_comparison_20 n (by omega) h30
  by_cases h40 : n < 40
  · exact hessenbergPermanent.finite_comparison_30 n (by omega) h40
  by_cases h50 : n < 50
  · exact hessenbergPermanent.finite_comparison_40 n (by omega) h50
  by_cases h60 : n < 60
  · exact hessenbergPermanent.finite_comparison_50 n (by omega) h60
  by_cases h70 : n < 70
  · exact hessenbergPermanent.finite_comparison_60 n (by omega) h70
  by_cases h80 : n < 80
  · exact hessenbergPermanent.finite_comparison_70 n (by omega) h80
  by_cases h90 : n < 90
  · exact hessenbergPermanent.finite_comparison_80 n (by omega) h90
  exact hessenbergPermanent.finite_comparison_90 n (by omega) hm

noncomputable def toeplitzDifference (w : ℕ → ℚ) : PowerSeries ℚ :=
  toeplitzReciprocal w * (1 - PowerSeries.X)

theorem toeplitzDifference.coeff_zero (w : ℕ → ℚ) :
    PowerSeries.coeff 0 (toeplitzDifference w) = 1 := by
  have h := toeplitzReciprocal.coeff_zero w
  rw [PowerSeries.coeff_zero_eq_constantCoeff] at h ⊢
  simp [toeplitzDifference, h]

theorem toeplitzDifference.coeff_succ (w : ℕ → ℚ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (toeplitzDifference w) =
      PowerSeries.coeff (m + 1) (toeplitzReciprocal w) -
        PowerSeries.coeff m (toeplitzReciprocal w) := by
  simp [toeplitzDifference, mul_sub]

theorem toeplitzDifference.recurrence (w : ℕ → ℚ) :
    toeplitzDifference w = (1 - PowerSeries.X) + toeplitzWeightSeries w * toeplitzDifference w := by
  unfold toeplitzDifference
  conv_lhs => rw [toeplitzReciprocal.recurrence]
  ring

theorem toeplitzDifference.coeff_one (w : ℕ → ℚ) :
    PowerSeries.coeff 1 (toeplitzDifference w) = w 0 - 1 := by
  simp [toeplitzDifference.coeff_succ, toeplitzReciprocal.coeff_succ,
    toeplitzReciprocal.coeff_zero]

theorem toeplitzDifference.coeff_succ_succ (w : ℕ → ℚ) (m : ℕ) :
    PowerSeries.coeff (m + 2) (toeplitzDifference w) =
      ∑ i ∈ Finset.range (m + 2), w i * PowerSeries.coeff (m + 1 - i) (toeplitzDifference w) := by
  conv_lhs => rw [toeplitzDifference.recurrence]
  simp [PowerSeries.coeff_one, PowerSeries.coeff_X, toeplitzWeightSeries.coeff_mul_succ,
    show m + 2 ≠ 1 by omega]

theorem toeplitzDifference.coeff_nonneg_succ_succ (w : ℕ → ℚ) (delta : ℚ) (m : ℕ)
    (hw : ∀ i < m + 2, 0 ≤ w i)
    (hfirst : -delta ≤ w 0 - 1)
    (hnext : ∀ i < m + 1, delta * w i ≤ w (i + 1)) :
    0 ≤ PowerSeries.coeff (m + 2) (toeplitzDifference w) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      rw [toeplitzDifference.coeff_succ_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [show m + 1 - m = 1 by omega]
      simp only [Nat.sub_self, toeplitzDifference.coeff_zero, toeplitzDifference.coeff_one, mul_one]
      have hsum : 0 ≤ ∑ i ∈ Finset.range m,
          w i * PowerSeries.coeff (m + 1 - i) (toeplitzDifference w) := by
        apply Finset.sum_nonneg
        intro i hi
        have hib := Finset.mem_range.mp hi
        have hdeg : m + 1 - i = (m - i - 1) + 2 := by omega
        rw [hdeg]
        exact mul_nonneg (hw i (by omega))
          (ih _ (by omega) (fun j hj => hw j (by omega)) (fun j hj => hnext j (by omega)))
      have ht : -delta * w m ≤ (w 0 - 1) * w m :=
        mul_le_mul_of_nonneg_right hfirst (hw m (by omega))
      have hnextm := hnext m (by omega)
      linarith

theorem toeplitzReciprocal.coeff_lower_ratio (v : ℕ → ℚ) (delta : ℚ) (m : ℕ)
    (hv : ∀ i < m + 1, 0 ≤ v i) (hfirst : delta ≤ v 0) :
    delta * PowerSeries.coeff m (toeplitzReciprocal v) ≤
      PowerSeries.coeff (m + 1) (toeplitzReciprocal v) := by
  rw [toeplitzReciprocal.coeff_succ, Finset.sum_range_succ']
  have hs : 0 ≤ ∑ i ∈ Finset.range m,
      v (i + 1) * PowerSeries.coeff (m - (i + 1)) (toeplitzReciprocal v) := by
    apply Finset.sum_nonneg
    intro i hi
    have hib := Finset.mem_range.mp hi
    exact mul_nonneg (hv _ (by omega))
      (toeplitzReciprocal.coeff_nonneg _ _ (fun j hj => hv j (by omega)))
  simp only [Nat.sub_zero]
  have h := mul_le_mul_of_nonneg_right hfirst
    (toeplitzReciprocal.coeff_nonneg v m (fun i hi => hv i (by omega)))
  linarith

theorem toeplitzDifference.product_coeff_mono (w v : ℕ → ℚ) (delta : ℚ) (m : ℕ)
    (hw : ∀ i < m + 1, 0 ≤ w i) (hv : ∀ i < m + 1, 0 ≤ v i)
    (hwfirst : -delta ≤ w 0 - 1) (hvfirst : delta ≤ v 0)
    (hnext : ∀ i < m, delta * w i ≤ w (i + 1)) :
    PowerSeries.coeff m (toeplitzReciprocal w * toeplitzReciprocal v) ≤
      PowerSeries.coeff (m + 1) (toeplitzReciprocal w * toeplitzReciprocal v) := by
  apply sub_nonneg.mp
  have hmul : (toeplitzReciprocal w * toeplitzReciprocal v) * (1 - PowerSeries.X) =
      toeplitzDifference w * toeplitzReciprocal v := by unfold toeplitzDifference; ring
  have hdiff : PowerSeries.coeff (m + 1) ((toeplitzReciprocal w * toeplitzReciprocal v) *
      (1 - PowerSeries.X)) =
      PowerSeries.coeff (m + 1) (toeplitzReciprocal w * toeplitzReciprocal v) -
        PowerSeries.coeff m (toeplitzReciprocal w * toeplitzReciprocal v) := by simp [mul_sub]
  rw [← hdiff, hmul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ', Finset.sum_range_succ']
  have hs : 0 ≤ ∑ i ∈ Finset.range m,
      PowerSeries.coeff (i + 1 + 1) (toeplitzDifference w) *
        PowerSeries.coeff (m + 1 - (i + 1 + 1)) (toeplitzReciprocal v) := by
    apply Finset.sum_nonneg
    intro i hi
    have hib := Finset.mem_range.mp hi
    exact mul_nonneg
      (toeplitzDifference.coeff_nonneg_succ_succ w delta i
        (fun j hj => hw j (by omega)) hwfirst (fun j hj => hnext j (by omega)))
      (toeplitzReciprocal.coeff_nonneg _ _ (fun j hj => hv j (by omega)))
  have h := toeplitzReciprocal.coeff_lower_ratio v delta m hv hvfirst
  have hpair := mul_le_mul_of_nonneg_right hwfirst
    (toeplitzReciprocal.coeff_nonneg v m (fun i hi => hv i (by omega)))
  simp only [Nat.sub_zero, Nat.zero_add, Nat.add_sub_cancel, toeplitzDifference.coeff_zero,
    toeplitzDifference.coeff_one, one_mul]
  linarith

theorem toeplitzReciprocal.coeff_le_of_prefix (w v : ℕ → ℚ) (delta : ℚ) (m : ℕ)
    (hw : ∀ i < m + 1, 0 ≤ w i) (hv : ∀ i < m + 1, 0 ≤ v i)
    (hwfirst : -delta ≤ w 0 - 1) (hvfirst : delta ≤ v 0)
    (hnext : ∀ i < m, delta * w i ≤ w (i + 1))
    (hsum : ∀ k ≤ m + 1, 0 ≤ ∑ i ∈ Finset.range k, (w i - v i)) :
    PowerSeries.coeff (m + 1) (toeplitzReciprocal v) ≤
      PowerSeries.coeff (m + 1) (toeplitzReciprocal w) := by
  apply sub_nonneg.mp
  rw [toeplitzReciprocal.coeff_sub_succ]
  have hp := toeplitzReciprocal.prefix_dominance (m + 1) w v
    (fun j => PowerSeries.coeff j (toeplitzReciprocal w * toeplitzReciprocal v)) hsum
  rw [show m + 1 - 1 = m by omega] at hp
  apply hp
  · intro i hi
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_nonneg
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact mul_nonneg (toeplitzReciprocal.coeff_nonneg _ _ (fun k hk => hw k (by omega)))
      (toeplitzReciprocal.coeff_nonneg _ _ (fun k hk => hv k (by omega)))
  · intro i hi
    have h := toeplitzDifference.product_coeff_mono w v delta (m - 1 - i)
      (fun k hk => hw k (by omega)) (fun k hk => hv k (by omega)) hwfirst hvfirst
      (fun k hk => hnext k (by omega))
    rw [show m + 1 - 2 - i = m - 1 - i by omega,
      show m - i = (m - 1 - i) + 1 by omega]
    exact h

theorem toeplitzReciprocal.coeff_upper_ratio (w : ℕ → ℚ) (m : ℕ)
    (hw : ∀ i < m + 1, 0 ≤ w i) (hfirst : w 0 ≤ 1)
    (hnext : ∀ i < m, w (i + 1) ≤ w i) :
    PowerSeries.coeff (m + 1) (toeplitzReciprocal w) ≤
      2 * PowerSeries.coeff m (toeplitzReciprocal w) := by
  rw [toeplitzReciprocal.coeff_succ, Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  have hfirstTerm := mul_le_mul_of_nonneg_right hfirst
    (toeplitzReciprocal.coeff_nonneg w m (fun i hi => hw i (by omega)))
  have htail : (∑ i ∈ Finset.range m,
        w (i + 1) * PowerSeries.coeff (m - (i + 1)) (toeplitzReciprocal w)) ≤
      PowerSeries.coeff m (toeplitzReciprocal w) := by
    cases m with
    | zero => simp [toeplitzReciprocal.coeff_zero]
    | succ m =>
      rw [toeplitzReciprocal.coeff_succ]
      apply Finset.sum_le_sum
      intro i hi
      have hib := Finset.mem_range.mp hi
      rw [show m + 1 - (i + 1) = m - i by omega]
      exact mul_le_mul_of_nonneg_right (hnext i hib)
        (toeplitzReciprocal.coeff_nonneg w _ (fun j hj => hw j (by omega)))
  linarith

theorem toeplitzReciprocal.coeff_const (q : ℚ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (toeplitzReciprocal (fun _ => q)) = q * (1 + q)^m := by
  have hf (k : ℕ) : PowerSeries.coeff (k + 1) (toeplitzReciprocal (fun _ => q)) =
      q * ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff i (toeplitzReciprocal (fun _ => q)) := by
    rw [toeplitzReciprocal.coeff_succ, Finset.mul_sum, ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    have hib := Finset.mem_range.mp hi
    rw [show k - (k + 1 - 1 - i) = i by omega]
  induction m with
  | zero => simp [hf, toeplitzReciprocal.coeff_zero]
  | succ m ih =>
      calc
        _ = q * (∑ i ∈ Finset.range (m + 1),
              PowerSeries.coeff i (toeplitzReciprocal (fun _ => q))) +
                q * PowerSeries.coeff (m + 1) (toeplitzReciprocal (fun _ => q)) := by
                  rw [hf (m + 1), Finset.sum_range_succ, mul_add]
        _ = _ := by
          rw [← hf, ih, pow_succ]
          ring

theorem toeplitzSequence.iterate_lower_ratio (g : ℕ → ℚ) (r : ℚ) (start : ℕ)
    (hr : 0 ≤ r) (hstep : ∀ k, start ≤ k → r * g (k + 1) ≤ g k)
    (k i : ℕ) (hk : start ≤ k) : r ^ i * g (k + i) ≤ g k := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
      calc
        _ = r * (r ^ i * g (k + 1 + i)) := by
          rw [show k + (i + 1) = k + 1 + i by omega, pow_succ']
          ring
        _ ≤ r * g (k + 1) := mul_le_mul_of_nonneg_left (ih (k + 1) (by omega)) hr
        _ ≤ g k := hstep k hk

theorem toeplitzReciprocal.product_coeff_upper (w v : ℕ → ℚ) (m : ℕ)
    (hw : ∀ i < m + 1, 0 ≤ w i) (hv : ∀ i < m + 1, 0 ≤ v i)
    (hfirst : w 0 ≤ 1) (hnext : ∀ i < m, w (i + 1) ≤ w i) :
    PowerSeries.coeff (m + 1) (toeplitzReciprocal w * toeplitzReciprocal v) ≤
      PowerSeries.coeff (m + 1) (toeplitzReciprocal v) +
        2 * PowerSeries.coeff m (toeplitzReciprocal w * toeplitzReciprocal v) := by
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_range_succ']
  simp only [toeplitzReciprocal.coeff_zero, Nat.sub_zero, one_mul]
  rw [add_comm (PowerSeries.coeff (m + 1) (toeplitzReciprocal v))]
  apply add_le_add_left
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hib := Finset.mem_range.mp hi
  rw [show m + 1 - (i + 1) = m - i by omega, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (toeplitzReciprocal.coeff_upper_ratio w i (fun j hj => hw j (by omega)) hfirst
      (fun j hj => hnext j (by omega)))
    (toeplitzReciprocal.coeff_nonneg _ _ (fun j hj => hv j (by omega)))

theorem toeplitzReciprocal.product_coeff_lower_tail (w v : ℕ → ℚ) (m : ℕ) (hm : 10 ≤ m)
    (hw : ∀ i < m + 1, 0 ≤ w i) (hv : ∀ i < m + 1, 0 ≤ v i)
    (hvfirst : v 0 ≤ 1) (hvnext : ∀ i < m, v (i + 1) ≤ v i)
    (hq : ∀ i < 10, (9 / 10 : ℚ) ≤ w i) :
    2 * PowerSeries.coeff (m + 1) (toeplitzReciprocal v) ≤
      PowerSeries.coeff m (toeplitzReciprocal w * toeplitzReciprocal v) := by
  let f := fun i => PowerSeries.coeff i (toeplitzReciprocal w)
  let g := fun i => PowerSeries.coeff i (toeplitzReciprocal v)
  have hg : ∀ i ≤ m + 1, 0 ≤ g i :=
    fun i hi => toeplitzReciprocal.coeff_nonneg v i (fun j hj => hv j (by omega))
  have hf : ∀ i ≤ m + 1, 0 ≤ f i :=
    fun i hi => toeplitzReciprocal.coeff_nonneg w i (fun j hj => hw j (by omega))
  have hgBound : ∀ i ≤ m, (1 / 2 : ℚ) ^ (i + 1) * g (m + 1) ≤ g (m - i) := by
    intro i hi
    induction i with
    | zero =>
      have hs := toeplitzReciprocal.coeff_upper_ratio v m hv hvfirst hvnext
      change g (m + 1) ≤ 2 * g m at hs
      simp only [Nat.sub_zero]
      linarith
    | succ i ih =>
      have hdeg : m - (i + 1) + 1 = m - i := by omega
      have hs := toeplitzReciprocal.coeff_upper_ratio v (m - (i + 1))
        (fun j hj => hv j (by omega)) hvfirst (fun j hj => hvnext j (by omega))
      change g (m - (i + 1) + 1) ≤ 2 * g (m - (i + 1)) at hs
      rw [hdeg] at hs
      have h := ih (by omega)
      rw [pow_succ]
      linarith
  have hfBound : ∀ i < 10, (9 / 10 : ℚ) * (1 + 9 / 10)^i ≤ f (i + 1) := by
    intro i hi
    rw [← toeplitzReciprocal.coeff_const (9 / 10) i]
    exact toeplitzReciprocal.coeff_mono_weights _ _ _ (fun j hj => by norm_num)
      (fun j hj => hq j (by omega))
  have hnumber := toeplitzReciprocal.comparison_constants.1
  calc
    _ ≤ (1 / 2 + ∑ k ∈ Finset.range 10, (9 / 10 : ℚ) * (1 + 9 / 10)^k / 2^(k + 2)) *
        g (m + 1) := mul_le_mul_of_nonneg_right hnumber.le (hg _ (le_refl _))
    _ ≤ ∑ i ∈ Finset.range 11, f i * g (m - i) := by
      rw [add_mul, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_range_succ']
      rw [add_comm (1 / 2 * g (m + 1))]
      have hfirst : 1 / 2 * g (m + 1) ≤ f 0 * g m := by
        have h := hgBound 0 (Nat.zero_le m)
        simpa [f, toeplitzReciprocal.coeff_zero] using h
      rw [Nat.sub_zero]
      apply add_le_add
      · apply Finset.sum_le_sum
        intro i hi
        have hib := Finset.mem_range.mp hi
        have h := mul_le_mul (hfBound i hib) (hgBound (i + 1) (by omega))
          (mul_nonneg (pow_nonneg (by norm_num) _) (hg _ (le_refl _))) (hf _ (by omega))
        rw [div_eq_mul_inv, ← inv_pow, show (2 : ℚ)⁻¹ = 1 / 2 by norm_num, mul_assoc]
        exact h
      · exact hfirst
    _ ≤ ∑ i ∈ Finset.range (m + 1), f i * g (m - i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intro i hi _
      have hib := Finset.mem_range.mp hi
      exact mul_nonneg (hf i (by omega)) (hg (m - i) (by omega))
    _ = _ := by
      simp [f, g, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem toeplitzReciprocal.product_coeff_ratio (w v : ℕ → ℚ) (m : ℕ) (hm : 10 ≤ m)
    (hw : ∀ i < m + 1, 0 ≤ w i) (hv : ∀ i < m + 1, 0 ≤ v i)
    (hwfirst : w 0 ≤ 1) (hvfirst : v 0 ≤ 1)
    (hwnext : ∀ i < m, w (i + 1) ≤ w i) (hvnext : ∀ i < m, v (i + 1) ≤ v i)
    (hq : ∀ i < 10, (9 / 10 : ℚ) ≤ w i) :
    (2 / 5 : ℚ) * PowerSeries.coeff (m + 1) (toeplitzReciprocal w * toeplitzReciprocal v) ≤
      PowerSeries.coeff m (toeplitzReciprocal w * toeplitzReciprocal v) := by
  linarith [toeplitzReciprocal.product_coeff_upper w v m hw hv hwfirst hwnext,
    toeplitzReciprocal.product_coeff_lower_tail w v m hm hw hv hvfirst hvnext hq]

theorem toeplitzSequence.one_sub_pow_lower (r : ℚ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (i : ℕ) :
    (1 - r) * (i + 1 : ℚ) * r ^ i ≤ 1 - r ^ (i + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
      have h₁ := mul_le_mul_of_nonneg_left ih hr
      have h₂ := mul_le_mul_of_nonneg_left ((pow_le_one₀ hr hr1 : r ^ (i + 1) ≤ 1))
        (sub_nonneg.mpr hr1)
      push_cast
      rw [pow_succ r (i + 1)]
      linarith [show (1 - r) * ((i : ℚ) + 1 + 1) * r^(i+1) =
        r * ((1-r) * ((i : ℚ)+1) * r^i) + (1-r)*r^(i+1) by rw [pow_succ]; ring]

def toeplitzTopWeight (n i : ℕ) : ℚ :=
  (↑(n - i) : ℚ) / ((n : ℚ) + 1)

def toeplitzSecondWeight (n i : ℕ) : ℚ :=
  if i = 0 then 1 else toeplitzTopWeight n i * ((n : ℚ) / ((n : ℚ) + 1)) ^ i

theorem toeplitzTopWeight.nonneg (n i : ℕ) : 0 ≤ toeplitzTopWeight n i := by
  unfold toeplitzTopWeight
  positivity

theorem toeplitzTopWeight.le_one (n i : ℕ) : toeplitzTopWeight n i ≤ 1 := by
  unfold toeplitzTopWeight
  apply (div_le_iff₀ (by positivity)).2
  have h : (↑(n - i) : ℚ) ≤ n := by exact_mod_cast Nat.sub_le n i
  linarith

theorem toeplitzTopWeight.antitone (n : ℕ) : Antitone (toeplitzTopWeight n) := by
  intro i j h
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.sub_le_sub_left h n

theorem toeplitzSecondWeight.nonneg (n i : ℕ) : 0 ≤ toeplitzSecondWeight n i := by
  unfold toeplitzSecondWeight
  split
  · norm_num
  · exact mul_nonneg (toeplitzTopWeight.nonneg n i) (by positivity)

theorem toeplitzSecondWeight.le_top_of_pos (n i : ℕ) (hi : i ≠ 0) :
    toeplitzSecondWeight n i ≤ toeplitzTopWeight n i := by
  rw [toeplitzSecondWeight, ite_eq_right hi]
  have hq : (n : ℚ) / ((n : ℚ) + 1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  simpa using mul_le_mul_of_nonneg_left
    (pow_le_one₀ (by positivity) hq : ((n : ℚ) / ((n : ℚ) + 1)) ^ i ≤ 1)
    (toeplitzTopWeight.nonneg n i)

theorem toeplitzSecondWeight.decreasing (n i : ℕ) :
    toeplitzSecondWeight n (i + 1) ≤ toeplitzSecondWeight n i := by
  cases i with
  | zero =>
      rw [show toeplitzSecondWeight n 0 = 1 by simp [toeplitzSecondWeight]]
      exact (toeplitzSecondWeight.le_top_of_pos n 1 (by omega)).trans
        (toeplitzTopWeight.le_one n 1)
  | succ i =>
      simp only [toeplitzSecondWeight, Nat.succ_ne_zero, ite_false]
      have hq : (n : ℚ) / ((n : ℚ) + 1) ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).2
        linarith
      apply mul_le_mul (toeplitzTopWeight.antitone n (by omega : i + 1 ≤ i + 2))
      · rw [pow_succ]
        exact mul_le_of_le_one_right (by positivity) hq
      · positivity
      · exact toeplitzTopWeight.nonneg n _

theorem toeplitzTopWeight.first_ten (n : ℕ) (hn : 100 ≤ n) (i : ℕ) (hi : i < 10) :
    (9 / 10 : ℚ) ≤ toeplitzTopWeight n i := by
  unfold toeplitzTopWeight
  apply (le_div_iff₀ (by positivity)).2
  rw [Nat.cast_sub (by omega)]
  have hn' : (100 : ℚ) ≤ n := by exact_mod_cast hn
  have hi' : (i : ℚ) ≤ 9 := by exact_mod_cast (show i ≤ 9 by omega)
  linarith

theorem toeplitzTopWeight.scaled_gap (n i : ℕ) (hn : 100 ≤ n) (hi : i < 11) :
    ((101 - (i + 2) : ℚ) / 101) * (i + 1) * (100 / 101)^i ≤
      ((n : ℚ) + 1) * (toeplitzTopWeight n (i + 1) - toeplitzSecondWeight n (i + 1)) := by
  let scale : ℚ := (n : ℚ) + 1
  let ratio : ℚ := (n : ℚ) / scale
  have hs : 0 < scale := by dsimp [scale]; positivity
  have hr : 0 ≤ ratio := by dsimp [ratio]; positivity
  have hr1 : ratio ≤ 1 := by
    apply (div_le_iff₀ hs).2
    simp [scale]
  have hn' : (100 : ℚ) ≤ n := by exact_mod_cast hn
  have hi' : (i : ℚ) ≤ 10 := by exact_mod_cast (show i ≤ 10 by omega)
  have hr100 : (100 / 101 : ℚ) ≤ ratio := by
    apply (le_div_iff₀ hs).2
    dsimp [scale]
    linarith
  have htop : ((101 - (i + 2) : ℚ) / 101) ≤ toeplitzTopWeight n (i + 1) := by
    unfold toeplitzTopWeight
    rw [Nat.cast_sub (by omega)]
    apply (le_div_iff₀ hs).2
    dsimp [scale]
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (n : ℚ) - 100 by linarith)
      (show 0 ≤ (i : ℚ) + 2 by positivity)]
  have heq : scale * (1 - ratio) = 1 := by
    dsimp [ratio]
    field_simp
    dsimp [scale]
    ring
  calc
    _ ≤ toeplitzTopWeight n (i + 1) * (i + 1) * ratio^i := by
      have hlo : 0 ≤ ((101 - (i + 2) : ℚ) / 101) := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right htop (by positivity))
        (pow_le_pow_left₀ (by norm_num) hr100 _) (by positivity)
        (mul_nonneg (toeplitzTopWeight.nonneg n _) (by positivity))
    _ = scale * toeplitzTopWeight n (i + 1) * ((1 - ratio) * (i + 1) * ratio^i) := by
      linear_combination -toeplitzTopWeight n (i + 1) * (i + 1) * ratio^i * heq
    _ ≤ scale * toeplitzTopWeight n (i + 1) * (1 - ratio^(i + 1)) :=
      mul_le_mul_of_nonneg_left (toeplitzSequence.one_sub_pow_lower ratio hr hr1 i)
        (mul_nonneg hs.le (toeplitzTopWeight.nonneg n _))
    _ = _ := by
      rw [toeplitzSecondWeight, ite_eq_right (by omega : i + 1 ≠ 0)]
      dsimp [scale, ratio]
      ring

theorem toeplitzTopWeight.large_comparison (m : ℕ) (hm : 99 ≤ m) :
    PowerSeries.coeff (m + 1) (toeplitzReciprocal (toeplitzSecondWeight (m + 1))) ≤
      PowerSeries.coeff (m + 1) (toeplitzReciprocal (toeplitzTopWeight (m + 1))) := by
  let n := m + 1
  let scale : ℚ := (n : ℚ) + 1
  let w := toeplitzTopWeight n
  let v := toeplitzSecondWeight n
  let g := fun k => PowerSeries.coeff k (toeplitzReciprocal w * toeplitzReciprocal v)
  have hn : 100 ≤ n := by dsimp [n]; omega
  have hs : 0 < scale := by dsimp [scale]; positivity
  have hg (i : ℕ) : 0 ≤ g i := by
    unfold g
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_nonneg fun j _ => mul_nonneg
      (toeplitzReciprocal.coeff_nonneg w j (fun k _ => toeplitzTopWeight.nonneg n k))
      (toeplitzReciprocal.coeff_nonneg v _ (fun k _ => toeplitzSecondWeight.nonneg n k))
  have hstep (k : ℕ) (hk : 10 ≤ k) : (2 / 5 : ℚ) * g (k + 1) ≤ g k :=
    toeplitzReciprocal.product_coeff_ratio w v k hk
      (fun i _ => toeplitzTopWeight.nonneg n i) (fun i _ => toeplitzSecondWeight.nonneg n i)
      (toeplitzTopWeight.le_one n 0) (by simp [v, toeplitzSecondWeight])
      (fun i _ => toeplitzTopWeight.antitone n (Nat.le_succ i))
      (fun i _ => toeplitzSecondWeight.decreasing n i)
      (toeplitzTopWeight.first_ten n hn)
  let bound := fun i : ℕ => ((101 - (i + 2) : ℚ) / 101) * (i + 1) * (100 / 101)^i
  have htail :
      g m ≤ ∑ i ∈ Finset.range m, scale * (w (i + 1) - v (i + 1)) * g (m - (i + 1)) := by
    calc
      g m ≤ (∑ i ∈ Finset.range 11, bound i * (2 / 5)^(i + 1)) * g m := by
        have h := mul_le_mul_of_nonneg_right toeplitzReciprocal.comparison_constants.2.le (hg m)
        simpa only [one_mul, bound, mul_assoc] using h
      _ ≤ ∑ i ∈ Finset.range 11, scale * (w (i + 1) - v (i + 1)) * g (m - (i + 1)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i hi
        have hib := Finset.mem_range.mp hi
        have hratio := toeplitzSequence.iterate_lower_ratio g (2 / 5) 10
          (by norm_num) hstep (m - (i + 1)) (i + 1) (by omega)
        rw [Nat.sub_add_cancel (by omega : i + 1 ≤ m)] at hratio
        rw [mul_assoc]
        exact mul_le_mul (toeplitzTopWeight.scaled_gap n i hn hib) hratio
          (mul_nonneg (by positivity) (hg m))
          (mul_nonneg hs.le (sub_nonneg.mpr (toeplitzSecondWeight.le_top_of_pos n _ (by omega))))
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        intro i hi _
        exact mul_nonneg
          (mul_nonneg hs.le (sub_nonneg.mpr (toeplitzSecondWeight.le_top_of_pos n _ (by omega))))
          (hg _)
  have hfirst : scale * (w 0 - v 0) = -1 := by
    dsimp [w, v, toeplitzTopWeight, toeplitzSecondWeight, scale]
    field_simp
    ring
  change PowerSeries.coeff (m + 1) (toeplitzReciprocal v) ≤
    PowerSeries.coeff (m + 1) (toeplitzReciprocal w)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hs
  rw [toeplitzReciprocal.coeff_sub_succ, Finset.mul_sum, Finset.sum_range_succ']
  simp only [← mul_assoc, Nat.sub_zero]
  change 0 ≤ (∑ i ∈ Finset.range m, scale * (w (i + 1) - v (i + 1)) * g (m - (i + 1))) +
    scale * (w 0 - v 0) * g m
  rw [hfirst, neg_one_mul]
  linarith

theorem hessenbergPermanent.prefix_maximal {k n : ℕ} (hkn : k ≤ n)
    (f : Fin n → ℚ) (hf : Antitone f) (e : Fin k ↪ Fin n) :
    ∑ i : Fin k, f (e i) ≤ ∑ i : Fin k, f (Fin.castLE hkn i) := by
  classical
  let A : Finset (Fin n) := Finset.univ.map e
  let B : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hkn)
  have hB (i : Fin n) : i ∈ B ↔ i.val < k := by
    simp only [B, Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_castLEEmb]
    constructor
    · rintro ⟨j, rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  have hcard : (A \ B).card = (B \ A).card :=
    Finset.card_sdiff_comm (by simp [A, B])
  cases k with
  | zero => simp
  | succ k =>
    let cutoff : Fin n := ⟨k, by omega⟩
    have hdiff : ∑ i ∈ A \ B, f i ≤ ∑ i ∈ B \ A, f i := by
      calc
        _ ≤ ∑ _ ∈ A \ B, f cutoff := by
          apply Finset.sum_le_sum
          intro i hi
          exact hf (show cutoff ≤ i by
            have hib := (Finset.mem_sdiff.mp hi).2
            rw [hB] at hib
            change k ≤ i.val
            omega)
        _ = ∑ _ ∈ B \ A, f cutoff := by simp [hcard]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          exact hf (show i ≤ cutoff by
            have hib := (hB i).mp (Finset.mem_sdiff.mp hi).1
            change i.val ≤ k
            omega)
    have ha : ∑ i ∈ A \ B, f i + ∑ i ∈ A ∩ B, f i = ∑ i ∈ A, f i := by
      simpa only [Finset.sdiff_inter_self_left] using
        Finset.sum_sdiff (s₁ := A ∩ B) (s₂ := A) (f := f) Finset.inter_subset_left
    have hb : ∑ i ∈ B \ A, f i + ∑ i ∈ A ∩ B, f i = ∑ i ∈ B, f i := by
      simpa only [Finset.sdiff_inter_self_right] using
        Finset.sum_sdiff (s₁ := A ∩ B) (s₂ := B) (f := f) Finset.inter_subset_right
    have h := add_le_add_left hdiff (∑ i ∈ A ∩ B, f i)
    rw [ha, hb] at h
    simpa [A, B] using h

def toeplitzSortedDiagonal (n lower i : ℕ) : ℕ :=
  if lower < n + 1 - i then n + 1 - i else n - i

theorem toeplitzSortedDiagonal.eq_rank (n : ℕ) (lower : Fin (n + 1)) (i : Fin n) :
    toeplitzSortedDiagonal n (lower.val + 1) i.val = (lower.succAbove i.rev).val + 1 := by
  have hi := i.isLt
  by_cases h : i.rev.castSucc < lower
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    change i.rev.val < lower.val at h
    simp only [Fin.val_rev] at h
    simp only [toeplitzSortedDiagonal, Fin.val_castSucc, Fin.val_rev]
    rw [ite_eq_right (by omega : ¬ lower.val + 1 < n + 1 - i.val)]
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    change ¬ i.rev.val < lower.val at h
    simp only [Fin.val_rev] at h
    simp only [toeplitzSortedDiagonal, Fin.val_succ, Fin.val_rev]
    rw [ite_eq_left (by omega : lower.val + 1 < n + 1 - i.val)]
    omega

theorem toeplitzSortedDiagonal.antitone (n lower : ℕ) :
    Antitone (toeplitzSortedDiagonal n lower) := by
  intro i j hij
  unfold toeplitzSortedDiagonal
  split <;> split <;> omega

theorem toeplitzSortedDiagonal.prefix_bound {n : ℕ} (order : Equiv.Perm (Fin (n + 2)))
    (k : ℕ) (hk : k ≤ n + 1) :
    (∑ i ∈ Finset.range k, (hessenbergPermanent.diagonals order i : ℚ)) ≤
      ∑ i ∈ Finset.range k, (toeplitzSortedDiagonal (n + 1) ((order 0).val + 1) i : ℚ) := by
  let pair := Equiv.Perm.decomposeFin' order
  have horder : Equiv.Perm.decomposeFin'Symm pair.1 pair.2 = order := by
    change Equiv.Perm.decomposeFin'.symm (Equiv.Perm.decomposeFin' order) = order
    exact Equiv.Perm.decomposeFin'.symm_apply_apply order
  have hzero : pair.1 = order 0 := by
    simpa using congrArg (fun p : Equiv.Perm (Fin (n + 2)) => p 0) horder
  let f : Fin (n + 1) → ℚ := fun i => toeplitzSortedDiagonal (n + 1) ((order 0).val + 1) i.val
  have hf : Antitone f := by
    intro a b h
    dsimp [f]
    exact_mod_cast toeplitzSortedDiagonal.antitone (n + 1) ((order 0).val + 1) (show a.val ≤ b.val from h)
  let e : Fin k ↪ Fin (n + 1) := (Fin.castLEEmb hk).trans (pair.2.toEmbedding.trans Fin.revPerm.toEmbedding)
  have htarget := hessenbergPermanent.prefix_maximal hk f hf e
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  convert htarget using 1 <;> try rfl
  apply Finset.sum_congr rfl
  intro i _
  have hi : (i : ℕ) + 1 < n + 2 := by have := i.isLt; omega
  simp only [f, e, Function.Embedding.trans_apply, Fin.coe_castLEEmb, Equiv.toEmbedding_apply,
    Fin.revPerm_apply, hessenbergPermanent.diagonals, dite_eq_left hi]
  rw [toeplitzSortedDiagonal.eq_rank, Fin.rev_rev, ← hzero]
  have hp := congrArg (fun p : Equiv.Perm (Fin (n + 2)) => p (Fin.castLE hk i).succ) horder
  simp only [Equiv.Perm.decomposeFin'Symm_succ] at hp
  exact_mod_cast congrArg (fun x : Fin (n + 2) => x.val + 1) hp.symm

theorem toeplitzSortedDiagonal.fixed_subdiagonal_maximum {n : ℕ}
    (order : Equiv.Perm (Fin (n + 2))) :
    (hessenbergToeplitzMatrix order).permanent ≤
      (hessenbergPermanent.shifted ((order 0).val + 1)
        (toeplitzSortedDiagonal (n + 1) ((order 0).val + 1)) 0 (n + 1)).permanent := by
  let lower := (order 0).val + 1
  let sorted := toeplitzSortedDiagonal (n + 1) lower
  let actual := hessenbergPermanent.diagonals order
  let w := fun i => (sorted i : ℚ) / lower
  let v := fun i => (actual i : ℚ) / lower
  let delta : ℚ := if lower = n + 2 then 1 / (lower : ℚ) else 0
  have hl : 0 < lower := by dsimp [lower]; omega
  have hlr : (0 : ℚ) < lower := by exact_mod_cast hl
  have hupper : lower ≤ n + 2 := (order 0).isLt
  have hsorted (heq : lower = n + 2) (i : ℕ) : sorted i = n + 1 - i := by
    dsimp [sorted, toeplitzSortedDiagonal]
    rw [ite_eq_right (by omega : ¬ lower < n + 1 + 1 - i)]
  have hw (i : ℕ) : 0 ≤ w i := div_nonneg (by positivity) hlr.le
  have hv (i : ℕ) : 0 ≤ v i := div_nonneg (by positivity) hlr.le
  have hwfirst : -delta ≤ w 0 - 1 := by
    by_cases hmax : lower = n + 2
    · simp only [delta, w, hmax, ite_true, hsorted hmax, Nat.sub_zero]
      push_cast
      field_simp
      ring_nf
      exact le_refl _
    · have ha : sorted 0 = n + 2 := by
        dsimp [sorted, toeplitzSortedDiagonal]
        rw [ite_eq_left (by omega : lower < n + 1 + 1)]
      simp only [delta, w, ha, hmax, ite_false, neg_zero, sub_nonneg]
      apply (le_div_iff₀ hlr).2
      simpa using (show (lower : ℚ) ≤ (n + 2 : ℕ) by exact_mod_cast hupper)
  have hvfirst : delta ≤ v 0 := by
    by_cases hmax : lower = n + 2
    · simp only [delta, v, hmax, ite_true]
      apply div_le_div_of_nonneg_right _ (by positivity)
      dsimp [actual, hessenbergPermanent.diagonals]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le (order 1).val)
    · simpa [delta, hmax] using hv 0
  have hnext (i : ℕ) (hi : i < n) : delta * w i ≤ w (i + 1) := by
    by_cases hmax : lower = n + 2
    · simp only [delta, w, hmax, ite_true, hsorted hmax]
      have hlpos : (0 : ℚ) < (n + 2 : ℕ) := by positivity
      have h₁ : (↑(n + 1 - i) : ℚ) / ↑(n + 2 : ℕ) ≤ 1 := by
        apply (div_le_iff₀ hlpos).2
        simpa using (show (↑(n + 1 - i) : ℚ) ≤ ↑(n + 2 : ℕ) by exact_mod_cast (show n + 1 - i ≤ n + 2 by omega))
      have h₂ : (1 : ℚ) ≤ ↑(n + 1 - (i + 1)) := by exact_mod_cast (show 1 ≤ n + 1 - (i + 1) by omega)
      rw [mul_comm, mul_one_div]
      exact div_le_div_of_nonneg_right (h₁.trans h₂) hlpos.le
    · simpa [delta, hmax] using hw (i + 1)
  have hp : ∀ k ≤ n + 1, 0 ≤ ∑ i ∈ Finset.range k, (w i - v i) := by
    intro k hk
    simp only [w, v, ← sub_div, ← Finset.sum_div, Finset.sum_sub_distrib]
    exact div_nonneg (sub_nonneg.mpr (toeplitzSortedDiagonal.prefix_bound order k hk)) hlr.le
  have h := toeplitzReciprocal.coeff_le_of_prefix w v delta n
    (fun i _ => hw i) (fun i _ => hv i) hwfirst hvfirst hnext hp
  change PowerSeries.coeff (n + 1) (toeplitzReciprocal (fun i => (actual i : ℚ) / lower)) ≤
    PowerSeries.coeff (n + 1) (toeplitzReciprocal (fun i => (sorted i : ℚ) / lower)) at h
  rw [hessenbergPermanent.coeff_div_lower _ hl, hessenbergPermanent.coeff_div_lower _ hl] at h
  have hcast := (div_le_div_iff_of_pos_right (pow_pos hlr _)).mp h
  rw [hessenbergPermanent.matrix_eq_shifted]
  exact_mod_cast hcast

theorem hessenbergPermanent.permanent_mono_weights (x y : ℕ) (d e : ℕ → ℕ) (m : ℕ)
    (hw : ∀ i < m, x ^ i * d i ≤ y ^ i * e i) :
    (hessenbergPermanent.shifted x d 0 m).permanent ≤
      (hessenbergPermanent.shifted y e 0 m).permanent := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [Matrix.permanent_isEmpty]
    | succ m =>
      rw [hessenbergPermanent.shifted_permanent_sum, hessenbergPermanent.shifted_permanent_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hib := Finset.mem_range.mp hi
      simp only [Nat.zero_add]
      exact Nat.mul_le_mul (hw i hib) (ih _ (by omega) (fun j hj => hw j (by omega)))

theorem toeplitzSortedDiagonal.weight_step (n x i : ℕ) (hx : 0 < x) (hxn : x < n) :
    x ^ i * toeplitzSortedDiagonal n x i ≤
      (x + 1) ^ i * toeplitzSortedDiagonal n (x + 1) i := by
  have hp : x ^ i ≤ (x + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ x) i
  unfold toeplitzSortedDiagonal
  by_cases h₁ : x < n + 1 - i
  · rw [ite_eq_left h₁]
    by_cases h₂ : x + 1 < n + 1 - i
    · rw [ite_eq_left h₂]
      exact Nat.mul_le_mul_right _ hp
    · rw [ite_eq_right h₂]
      have heq : n + 1 - i = x + 1 := by omega
      have hd : n - i = x := by omega
      have hi : 0 < i := by omega
      rw [heq, hd, show i = (i - 1) + 1 by omega, pow_succ, pow_succ]
      have hp' : x ^ (i - 1) ≤ (x + 1) ^ (i - 1) := Nat.pow_le_pow_left (Nat.le_succ x) (i - 1)
      calc
        _ = x ^ (i - 1) * (x * (x + 1)) := by ac_rfl
        _ ≤ (x + 1) ^ (i - 1) * (x * (x + 1)) := Nat.mul_le_mul_right _ hp'
        _ = _ := by ac_rfl
  · rw [ite_eq_right h₁, ite_eq_right (by omega : ¬ x + 1 < n + 1 - i)]
    exact Nat.mul_le_mul_right _ hp

theorem toeplitzSortedDiagonal.permanent_le_second (n x : ℕ) (hx : 0 < x) (hxn : x ≤ n) :
    (hessenbergPermanent.shifted x (toeplitzSortedDiagonal n x) 0 n).permanent ≤
      (hessenbergPermanent.shifted n (toeplitzSortedDiagonal n n) 0 n).permanent := by
  let p := fun lo => (hessenbergPermanent.shifted lo (toeplitzSortedDiagonal n lo) 0 n).permanent
  change p x ≤ p n
  have step (k : ℕ) (hk : x ≤ k) (hkn : k < n) : p k ≤ p (k + 1) :=
    hessenbergPermanent.permanent_mono_weights _ _ _ _ _ fun i _ =>
      toeplitzSortedDiagonal.weight_step n k i (by omega) hkn
  have go (k : ℕ) (hk : x ≤ k) : k ≤ n → p x ≤ p k := by
    induction k, hk using Nat.le_induction with
    | base => intro h; exact le_rfl
    | succ k hk ih => intro h; exact (ih (by omega)).trans (step k hk (by omega))
  exact go n hxn le_rfl

theorem toeplitzSortedDiagonal.top_eq (n i : ℕ) :
    toeplitzSortedDiagonal n (n + 1) i = n - i := by
  unfold toeplitzSortedDiagonal
  rw [ite_eq_right (by omega : ¬ n + 1 < n + 1 - i)]

theorem toeplitzSortedDiagonal.second_eq (n i : ℕ) :
    toeplitzSortedDiagonal n n i = if i = 0 then n + 1 else n - i := by
  cases i <;> simp [toeplitzSortedDiagonal]

theorem toeplitzTopWeight.eq_weights (n : ℕ) :
    (fun i => (((n + 1 : ℕ) : ℚ)^i * ((n - i : ℕ) : ℚ)) / ((n : ℚ) + 1)^(i + 1)) =
      toeplitzTopWeight n := by
  funext i
  unfold toeplitzTopWeight
  push_cast
  rw [pow_succ]
  have h : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

theorem toeplitzSecondWeight.eq_weights (n : ℕ) :
    (fun i => ((n : ℚ)^i * ((if i = 0 then n + 1 else n - i : ℕ) : ℚ)) /
      ((n : ℚ) + 1)^(i + 1)) = toeplitzSecondWeight n := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp [toeplitzSecondWeight, show (n : ℚ) + 1 ≠ 0 by positivity]
  · rw [toeplitzSecondWeight, ite_eq_right hi, ite_eq_right hi, div_pow, pow_succ]
    unfold toeplitzTopWeight
    have h : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp

theorem hessenbergPermanent.compare_top_two (n : ℕ) (hn : 7 ≤ n) :
    (hessenbergPermanent.shifted n (fun i => if i = 0 then n + 1 else n - i) 0 n).permanent ≤
      (hessenbergPermanent.shifted (n + 1) (fun i => n - i) 0 n).permanent := by
  by_cases hsmall : n < 100
  · have h := hessenbergPermanent.finite_comparison n hn hsmall
    simpa [toeplitzSecondCandidate, toeplitzTopCandidate, hessenbergPermanent.table_head] using h
  · have hc : PowerSeries.coeff n (toeplitzReciprocal (toeplitzSecondWeight n)) ≤
        PowerSeries.coeff n (toeplitzReciprocal (toeplitzTopWeight n)) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact toeplitzTopWeight.large_comparison m (by omega)
    have hs : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    rw [← toeplitzSecondWeight.eq_weights, ← toeplitzTopWeight.eq_weights,
      hessenbergPermanent.coeff_eq_scaled_permanent _ _ hs.ne',
      hessenbergPermanent.coeff_eq_scaled_permanent _ _ hs.ne'] at hc
    have hu := (div_le_div_iff_of_pos_right (pow_pos hs n)).mp hc
    rw [← hessenbergPermanent.cast_shifted, ← hessenbergPermanent.cast_shifted] at hu
    exact_mod_cast hu

theorem hessenbergPermanent.reverse_lower (n : ℕ) :
    ((Fin.revPerm : Equiv.Perm (Fin (n + 1))) 0).val + 1 = n + 1 := by
  simp [Fin.revPerm_apply]

theorem hessenbergPermanent.reverse_diagonals (n : ℕ) :
    hessenbergPermanent.diagonals (Fin.revPerm : Equiv.Perm (Fin (n + 1))) =
      fun i => n - i := by
  funext i
  unfold hessenbergPermanent.diagonals
  split
  · simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  · omega

theorem hessenbergPermanent.reverse_maximum (n : ℕ) (hn : 7 ≤ n)
    (order : Equiv.Perm (Fin (n + 1))) :
    (hessenbergToeplitzMatrix order).permanent ≤
      (hessenbergToeplitzMatrix (Fin.revPerm : Equiv.Perm (Fin (n + 1)))).permanent := by
  have hsort :
      (hessenbergToeplitzMatrix order).permanent ≤
        (hessenbergPermanent.shifted ((order 0).val + 1)
          (toeplitzSortedDiagonal n ((order 0).val + 1)) 0 n).permanent := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    subst n
    exact toeplitzSortedDiagonal.fixed_subdiagonal_maximum order
  rw [hessenbergPermanent.matrix_eq_shifted Fin.revPerm, hessenbergPermanent.reverse_lower,
    hessenbergPermanent.reverse_diagonals]
  apply hsort.trans
  have hl := (order 0).isLt
  by_cases htop : (order 0).val + 1 = n + 1
  · rw [htop, funext (toeplitzSortedDiagonal.top_eq n)]
  · have hsecond := toeplitzSortedDiagonal.permanent_le_second n ((order 0).val + 1)
      (by omega) (by omega)
    apply hsecond.trans
    rw [funext (toeplitzSortedDiagonal.second_eq n)]
    exact hessenbergPermanent.compare_top_two n hn

theorem wishpool_solution : wishpool_target_prop := hessenbergPermanent.reverse_maximum
