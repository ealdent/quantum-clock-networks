import SliceBranchCoherentArms

/-! # Quantitative interference cost for approximately separated branches -/
noncomputable section
namespace ADM.Slice.Branch.Coherent
open Pair
open scoped Topology InnerProductSpace InnerProduct ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P A L : Op E} {x y u v : E} {ε : ℝ}

omit [CompleteSpace E] in
private theorem norm_two : ‖(2:ℂ)‖ = 2 := by
  rw [← Complex.ofReal_ofNat,Complex.norm_real,Real.norm_ofNat]

omit [CompleteSpace E] in
private theorem normalization (z : E) (L : Op E) :
    ‖2 * ⟪normalized z,L (normalized z)⟫_ℂ - ⟪z,L z⟫_ℂ‖ ≤ |2 - ‖z‖^2| * ‖L‖ := by
  have he : (‖z‖:ℂ) • normalized z = z := by
    by_cases hz : z = 0
    · simp [hz,normalized]
    rw [normalized,smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr hz)),one_smul]
  have hx : ⟪z,L z⟫_ℂ = ((‖z‖^2:ℝ):ℂ) * ⟪normalized z,L (normalized z)⟫_ℂ := by
    calc
      _ = ⟪(‖z‖:ℂ) • normalized z,L ((‖z‖:ℂ) • normalized z)⟫_ℂ := by rw [he]
      _ = _ := by
        rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,
          ← sq,Complex.ofReal_pow]
  have hn : ‖normalized z‖ ≤ 1 := by
    by_cases hz : z = 0
    · simp [hz,normalized]
    exact (normalized_unit hz).le
  rw [hx,← sub_mul,norm_mul,← Complex.ofReal_ofNat,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hn).trans (L.unit_le_opNorm _ hn))) (abs_nonneg _)

omit [CompleteSpace E] in
private theorem compare (p m u v : ℂ) :
    2 * ‖p - m‖ ≤ ‖2*p-u‖ + ‖u-v‖ + ‖2*m-v‖ := by
  have hs := (norm_sub_le (2*p-u+(u-v)) (2*m-v)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  rwa [show 2*p-u+(u-v)-(2*m-v) = 2*(p-m) by ring,norm_mul,norm_two] at hs

/-- Complex matrix estimates for all bounded operators. No unit-norm
or self-adjointness condition is imposed on the test. -/
theorem cost (hP : IsStarProjection P) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) (L : Op E) :
    ‖⟪plus x y,L (plus x y)⟫_ℂ - ⟪minus x y,L (minus x y)⟫_ℂ‖ ≤
      2*‖L*P-P*L‖ + 8*‖L‖*ε := by
  have sz := sizes hx hy (arm_overlap hP hx hy hp hn)
  have h₁ := (normalization (x+y) L).trans (mul_le_mul_of_nonneg_right sz.1 (norm_nonneg _))
  have h₂ := (normalization (x-y) L).trans (mul_le_mul_of_nonneg_right sz.2 (norm_nonneg _))
  have he : ⟪x+y,L (x+y)⟫_ℂ - ⟪x-y,L (x-y)⟫_ℂ =
      2*(⟪x,L y⟫_ℂ + ⟪y,L x⟫_ℂ) := by
    simp only [map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right]
    ring
  have hm : ‖⟪x+y,L (x+y)⟫_ℂ - ⟪x-y,L (x-y)⟫_ℂ‖ ≤
      2*((2*‖L‖*ε + ‖L*P-P*L‖)+(2*‖L‖*ε + ‖L*P-P*L‖)) := by
    rw [he,norm_mul,norm_two]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (cross hP hx hy hp hn L) (reverse_cross hP hx hy hp hn L))) (by norm_num)
  have hu := (compare _ _ _ _).trans (add_le_add (add_le_add h₁ hm) h₂)
  unfold plus minus
  linarith only [hu]

theorem commutant_gap (hP : IsStarProjection P) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) (hc : Commute L P) :
    ‖⟪plus x y,L (plus x y)⟫_ℂ - ⟪minus x y,L (minus x y)⟫_ℂ‖ ≤ 8*‖L‖*ε := by
  have hi := cost hP hx hy hp hn L
  rwa [hc.eq,sub_self,norm_zero,mul_zero,zero_add] at hi

theorem indistinguishable (hP : IsStarProjection P) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : P x = x) (hn : P y = 0) (hc : Commute L P) :
    ⟪plus x y,L (plus x y)⟫_ℂ = ⟪minus x y,L (minus x y)⟫_ℂ := by
  have he := commutant_gap (ε:=0) hP hx hy (by rw [hp,sub_self,norm_zero])
    (by rw [hn,norm_zero]) hc
  rw [mul_zero,norm_le_zero_iff] at he
  exact sub_eq_zero.mp he

#print axioms cost
#print axioms commutant_gap
#print axioms indistinguishable
end ADM.Slice.Branch.Coherent
