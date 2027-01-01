import TorusReferenceOptimal

/-! # Exact minimax error on a fixed pair of reversed pure states -/
noncomputable section
namespace ADM.Quantum.Reference
open scoped InnerProductSpace ComplexConjugate
open Set
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {J : X ≃ₗᵢ[ℝ] X} {F : X →L[ℂ] X} {p : ℝ}
set_option maxHeartbeats 640000


variable {x y : X} {G : Two X →L[ℂ] Two X}

private theorem square_div (t : ℝ) : t⁻¹ * t^2 = t := by
  by_cases ht : t = 0
  · simp [ht]
  rw [sq,← mul_assoc,inv_mul_cancel₀ ht,one_mul]

private theorem self_unit (hx : ‖x‖ = 1) : ‖⟪x,x⟫_ℂ‖^2 = 1 := by
  simp [inner_self_eq_norm_sq_to_K,hx]

theorem optimal_left (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    born x (optimal x y) = (1 + separation x y)/2 := by
  rw [optimal_born,hx,one_pow,projector_born,projector_born,self_unit hx,norm_inner_symm,
    ← separation_sq hx hy,square_div]

theorem optimal_right (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    born y (optimal x y) = (1 - separation x y)/2 := by
  rw [optimal_born,hy,one_pow,projector_born,projector_born,self_unit hy,
    ← neg_sub 1 (‖⟪x,y⟫_ℂ‖^2),← separation_sq hx hy,mul_neg,square_div,sub_eq_add_neg]

theorem worst_sharp [CompleteSpace X] (h : Reversal J) (hp : p ∈ Icc (0:ℝ) 1)
    (hg : Effect G) (hi : Invariant J G) (hx : ‖x‖ = 1) :
    (1-p*separation x (J x))/2 ≤ worst J p G x := by
  have hy : ‖J x‖ = 1 := by rw [J.norm_map,hx]
  have hc := mul_le_mul_of_nonneg_left (hg.first.contrast_le hx hy) hp.1
  rw [← contrast h hp hi x] at hc
  rw [worst]
  apply le_max_iff.mpr
  by_cases hv : (1-p*separation x (J x))/2 ≤ 1-prob p G x
  · exact Or.inl hv
  · exact Or.inr (by linarith only [hc,hv])

theorem optimal_branches (h : Reversal J) (hp : p ∈ Icc (0:ℝ) 1) (hx : ‖x‖ = 1) :
    prob p (block h (optimal x (J x))) x = (1+p*separation x (J x))/2 ∧
    prob p (block h (optimal x (J x))) (J x) = (1-p*separation x (J x))/2 := by
  have hy : ‖J x‖ = 1 := by rw [J.norm_map,hx]
  rw [block_prob_rev h hp,block_prob h hp,optimal_left hx hy,optimal_right hx hy]
  constructor <;> ring

theorem worst_optimal (h : Reversal J) (hp : p ∈ Icc (0:ℝ) 1) (hx : ‖x‖ = 1) :
    worst J p (block h (optimal x (J x))) x = (1-p*separation x (J x))/2 := by
  rw [worst,(optimal_branches h hp hx).1,(optimal_branches h hp hx).2,
    show 1-(1+p*separation x (J x))/2 = (1-p*separation x (J x))/2 from by ring,max_self]

/-- Exact two-hypothesis minimax risk, attained by one invariant binary effect.
The effect may depend on the two specified hypotheses. -/
theorem minimax [CompleteSpace X] (h : Reversal J) (hp : p ∈ Icc (0:ℝ) 1) (hx : ‖x‖ = 1) :
    IsLeast {r : ℝ | ∃ G : Two X →L[ℂ] Two X, Effect G ∧ Invariant J G ∧ worst J p G x = r}
      ((1-p*separation x (J x))/2) := by
  have hy : ‖J x‖ = 1 := by rw [J.norm_map,hx]
  refine ⟨⟨block h (optimal x (J x)),block_effect h (optimal_effect hx hy),block_invariant h _,
    worst_optimal h hp hx⟩,?_⟩
  rintro r ⟨G,hg,hi,rfl⟩
  exact worst_sharp h hp hg hi hx

#print axioms optimal_left
#print axioms optimal_right
#print axioms worst_sharp
#print axioms optimal_branches
#print axioms worst_optimal
#print axioms minimax
end ADM.Quantum.Reference
