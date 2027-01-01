import GowdySpectrumPairs

/-!
# Bounded regularized operator

For fixed `n`, the number term uses only the first `n` frequencies.
The mixed pair term is the only contribution to the skew part.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum.Regular
open MeasureTheory Weyl Physical Renorm Product Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048



abbrev Endo := Sector →L[ℂ] Sector

def cross (U V : Endo) : Endo := (ContinuousLinearMap.adjoint U).comp V

theorem cross_right (U V : Endo) (x y : Sector) :
    ⟪x,cross U V y⟫_ℂ = ⟪U x,V y⟫_ℂ := ContinuousLinearMap.adjoint_inner_right U x (V y)

theorem cross_left (U V : Endo) (x y : Sector) :
    ⟪cross U V x,y⟫_ℂ = ⟪V x,U y⟫_ℂ := ContinuousLinearMap.adjoint_inner_left U y (V x)

def diag (n i : ℕ) : Endo :=
  cross (first n i) (first n i) + cross (second n i) (second n i)

def coeff (A : Prescription) (n i : ℕ) : ℝ := (A.F i).mean * (keep n i)^2 / (leak n i)^2

def number (A : Prescription) (n : ℕ) : Endo :=
  ∑ i ∈ Finset.range n, (coeff A n i:ℂ) • diag n i

def mass (A : Prescription) : ℝ := 2 * ∑' i, ((A.F i).mean - A.c i)

def L (A : Prescription) (n : ℕ) : Endo :=
  (mass A:ℂ) • B n + number A n + cross (create A n) (D n) +
    cross (D n) (create A n) - cross (D n) (mix A n)

theorem number_symm (A : Prescription) (n : ℕ) (x y : Sector) :
    ⟪x,number A n y⟫_ℂ = ⟪number A n x,y⟫_ℂ := by
  simp only [number,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    diag,ContinuousLinearMap.add_apply,sum_inner,inner_sum,inner_smul_right,inner_smul_left,
    inner_add_left,inner_add_right,cross_left,cross_right,Complex.conj_ofReal]

theorem skew (A : Prescription) (n : ℕ) (x y : Sector) :
    ⟪x,L A n y⟫_ℂ - ⟪L A n x,y⟫_ℂ =
    ⟪mix A n x,D n y⟫_ℂ - ⟪D n x,mix A n y⟫_ℂ := by
  simp only [L,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,inner_add_right,inner_sub_left,inner_sub_right,inner_add_left,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,cross_left,cross_right,
    number_symm,B_symm]
  ring

theorem skew_bound (A : Prescription) (n : ℕ) (x y : Sector) :
    ‖⟪x,L A n y⟫_ℂ - ⟪L A n x,y⟫_ℂ‖ ≤ (2 * margin A) * ‖x‖ * ‖y‖ := by
  rw [skew]
  refine (norm_sub_le _ _).trans ?_
  have h₁ := (norm_inner_le_norm (𝕜 := ℂ) (mix A n x) (D n y)).trans
    (mul_le_mul (mix_bound A n x) (D_bound n y) (norm_nonneg _)
      (mul_nonneg (margin_nonneg _) (norm_nonneg _)))
  have h₂ := (norm_inner_le_norm (𝕜 := ℂ) (D n x) (mix A n y)).trans
    (mul_le_mul (D_bound n x) (mix_bound A n y) (norm_nonneg _) (norm_nonneg _))
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))

theorem number_site (A : Prescription) (n i : ℕ) (w z : Modes) :
    ⟪gen w,((coeff A n i:ℂ) • diag n i) (gen z)⟫_ℂ =
      ((A.F i).mean:ℂ) * (keep n i:ℂ)^2 * overlap (w.val i) (z.val i) *
        ⟪D n (gen w),D n (gen z)⟫_ℂ := by
  simp only [coeff,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    ContinuousLinearMap.smul_apply,diag,ContinuousLinearMap.add_apply,
    inner_smul_right,inner_add_right,cross_right,first_apply,second_apply,
    inner_smul_left,map_mul,Complex.conj_ofReal,overlap]
  have h : (leak n i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (leak_pos n i).ne'
  field_simp

theorem number_matrix (A : Prescription) (n : ℕ) (w z : Modes) {N : ℕ} (hn : n ≤ N) :
    ⟪gen w,number A n (gen z)⟫_ℂ =
      (∑ i ∈ Finset.range N, ((A.F i).mean:ℂ) * (keep n i:ℂ)^2 * overlap (w.val i) (z.val i)) *
        ⟪D n (gen w),D n (gen z)⟫_ℂ := by
  rw [number,ContinuousLinearMap.sum_apply,inner_sum,Finset.sum_mul]
  simp only [number_site]
  refine Finset.sum_subset (Finset.range_mono hn) ?_
  intro i _ hi
  rw [Finset.mem_range] at hi
  simp [keep,hi]

#print axioms skew_bound
#print axioms number_matrix
end ADM.Gowdy.Operator.Spectrum.Regular
