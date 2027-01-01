import SliceBranchCoherentProjection

/-! # Uniform phase choice and exact discrimination of a calibrated pair -/
noncomputable section
namespace ADM.Slice.Branch.Coherent
open Pair
open scoped Topology InnerProductSpace InnerProduct ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P A L : Op E} {x y u v : E} {ε : ℝ}

/-- The phase is arbitrary, so the estimates are uniform under any
choice that depends on the prepared arms. -/
theorem all_phases (hP : IsStarProjection P) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) (he : ε ≤ 1/16)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) : Contrast P (plus x (ζ • y)) (minus x (ζ • y)) ε :=
  contrast hP hx (by rw [norm_smul,hζ,hy,mul_one]) hp
    (by rwa [map_smul,norm_smul,hζ,one_mul]) he

/-- Set the phase origin so the arm overlap is real and nonnegative.
This uses knowledge of the prepared pair. -/
def align (x y : E) : ℂ :=
  if ⟪x,y⟫_ℂ = 0 then 1 else (‖⟪x,y⟫_ℂ‖:ℂ)/⟪x,y⟫_ℂ

omit [CompleteSpace E] in
theorem align_unit (x y : E) : ‖align x y‖ = 1 := by
  unfold align
  split
  · exact norm_one
  rename_i h
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

omit [CompleteSpace E] in
theorem align_inner (x y : E) : ⟪x,align x y • y⟫_ℂ = (‖⟪x,y⟫_ℂ‖:ℂ) := by
  rw [inner_smul_right,align]
  split
  · rename_i h
    rw [h,mul_zero,norm_zero,Complex.ofReal_zero]
  rename_i h
  rw [div_mul_cancel₀ _ h]

omit [CompleteSpace E] in
theorem align_orthogonal (hx : ‖x‖=1) (hy : ‖y‖=1) :
    ⟪plus x (align x y • y),minus x (align x y • y)⟫_ℂ = 0 := by
  let z := align x y • y
  have hz : ‖z‖ = 1 := by unfold z; rw [norm_smul,align_unit,hy,mul_one]
  have he : ⟪z,x⟫_ℂ = ⟪x,z⟫_ℂ := by
    rw [← inner_conj_symm]
    unfold z
    rw [align_inner,Complex.conj_ofReal]
  have h : ⟪x+z,x-z⟫_ℂ = 0 := by
    rw [inner_add_left,inner_sub_right,inner_sub_right,inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K,hx,hz,he]
    abel
  change ⟪normalized (x+z),normalized (x-z)⟫_ℂ = 0
  rw [normalized,normalized,inner_smul_left,inner_smul_right,h,mul_zero,mul_zero]

/-- Perfect acceptance and rejection already at finite separation error,
if the input phase origin is chosen from the arm overlap. -/
theorem aligned (hP : IsStarProjection P) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) (he : ε ≤ 1/16) :
    let u := plus x (align x y • y)
    let v := minus x (align x y • y)
    Contrast P u v ε ∧ ⟪u,v⟫_ℂ = 0 ∧ select u v = 0 ∧ born (select u) v = 0 := by
  have hs := all_phases hP hx hy hp hn he _ (align_unit x y)
  have ho := align_orthogonal hx hy
  refine ⟨hs,ho,?_,?_⟩
  · rw [select_apply,ho,zero_smul]
  · rw [select_born hs.unit,ho,norm_zero]
    norm_num

#print axioms all_phases
#print axioms align_orthogonal
#print axioms aligned
end ADM.Slice.Branch.Coherent
