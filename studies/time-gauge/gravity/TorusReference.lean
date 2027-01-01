import TorusReferenceContrast

/-! # Implementing every single-copy test with an invariant joint effect -/
noncomputable section
namespace ADM.Quantum.Reference
open scoped InnerProductSpace ComplexConjugate
open Set
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {J : X ≃ₗᵢ[ℝ] X} {F : X →L[ℂ] X} {p : ℝ}
set_option maxHeartbeats 640000

variable {G : Two X →L[ℂ] Two X}

def block (h : Reversal J) (F : X →L[ℂ] X) : Two X →L[ℂ] Two X :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ X X
  e.symm.toContinuousLinearMap.comp
    ((F.prodMap (mirror h F)).comp e.toContinuousLinearMap)

theorem block_apply (h : Reversal J) (F : X →L[ℂ] X) (v : Two X) :
    block h F v = join (F v.ofLp.1) (mirror h F v.ofLp.2) := rfl

theorem block_invariant (h : Reversal J) (F : X →L[ℂ] X) : Invariant J (block h F) := by
  intro v
  rw [block_apply,block_apply,J₂_join]
  change join (F (J v.ofLp.2)) (mirror h F (J v.ofLp.1)) = _
  rw [mirror_apply,mirror_apply,h.inv,h.inv]

theorem first_block (h : Reversal J) (F : X →L[ℂ] X) : first (block h F) = F := by
  ext x
  rfl

theorem block_born (h : Reversal J) (F : X →L[ℂ] X) (v : Two X) :
    born v (block h F) = born v.ofLp.1 F + born (J v.ofLp.2) F := by
  rw [← mirror_born h F v.ofLp.2]
  exact Complex.add_re _ _

theorem block_effect [CompleteSpace X] (h : Reversal J) (hf : Effect F) :
    Effect (block h F) := by
  constructor
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    exact congrArg₂ (· + ·) (show ⟪F x.ofLp.1,y.ofLp.1⟫_ℂ = ⟪x.ofLp.1,F y.ofLp.1⟫_ℂ from
      hf.sa.isSymmetric _ _) (show ⟪mirror h F x.ofLp.2,y.ofLp.2⟫_ℂ =
        ⟪x.ofLp.2,mirror h F y.ofLp.2⟫_ℂ from (hf.mirror h).sa.isSymmetric _ _)
  · intro v
    rw [block_born,WithLp.prod_norm_sq_eq_of_L2]
    have hv := hf.range v.ofLp.1
    have hw := hf.range (J v.ofLp.2)
    rw [J.norm_map] at hw
    exact ⟨add_nonneg hv.1 hw.1,add_le_add hv.2 hw.2⟩

theorem born_real_smul (F : X →L[ℂ] X) (a : ℝ) (x : X) :
    born ((a:ℂ) • x) F = a^2 * born x F := by
  simp only [born,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem block_prob (h : Reversal J) (hp : p ∈ Icc (0:ℝ) 1)
    (F : X →L[ℂ] X) (x : X) :
    prob p (block h F) x =
      (1+p)/2 * born x F + (1-p)/2 * born (J x) F := by
  rw [prob,block_born,prepare]
  change born ((plus p:ℂ) • x) F + born (J ((minus p:ℂ) • x)) F = _
  rw [h.anti,Complex.conj_ofReal,born_real_smul,born_real_smul,(squares hp).1,(squares hp).2]

theorem block_prob_rev (h : Reversal J) (hp : p ∈ Icc (0:ℝ) 1)
    (F : X →L[ℂ] X) (x : X) :
    prob p (block h F) (J x) =
      (1-p)/2 * born x F + (1+p)/2 * born (J x) F := by
  rw [block_prob h hp,h.inv,add_comm]

/-- This is equality of the full attainable contrast sets, at any fixed
physical state. No optimization or attainment assumptions enter. -/
theorem contrast_iff [CompleteSpace X] (h : Reversal J) (hp : p ∈ Icc (0:ℝ) 1)
    (x : X) (t : ℝ) :
    (∃ G : Two X →L[ℂ] Two X, Effect G ∧ Invariant J G ∧ prob p G x - prob p G (J x) = t) ↔
    ∃ F : X →L[ℂ] X, Effect F ∧ p * (born x F - born (J x) F) = t := by
  constructor
  · rintro ⟨G,hg,hi,hx⟩
    exact ⟨first G,hg.first,(contrast h hp hi x).symm.trans hx⟩
  · rintro ⟨F,hf,ht⟩
    refine ⟨block h F,block_effect h hf,block_invariant h F,?_⟩
    rw [contrast h hp (block_invariant h F),first_block,ht]

theorem contrast_bound [CompleteSpace X] (h : Reversal J) (hp : p ∈ Icc (0:ℝ) 1)
    (hg : Effect G) (hi : Invariant J G) {x : X} (hx : ‖x‖ = 1) :
    |prob p G x - prob p G (J x)| ≤ p := by
  have h₁ := hg.first.range x
  have h₂ := hg.first.range (J x)
  rw [hx,one_pow] at h₁
  rw [J.norm_map,hx,one_pow] at h₂
  rw [contrast h hp hi,abs_mul,abs_of_nonneg hp.1]
  exact mul_le_of_le_one_right hp.1 (abs_sub_le_iff.mpr
    ⟨(sub_le_self _ h₂.1).trans h₁.2,(sub_le_self _ h₁.1).trans h₂.2⟩)

theorem worst_lower [CompleteSpace X] (h : Reversal J) (hp : p ∈ Icc (0:ℝ) 1)
    (hg : Effect G) (hi : Invariant J G) {x : X} (hx : ‖x‖ = 1) :
    (1-p)/2 ≤ worst J p G x := by
  have hc := (abs_le.mp (contrast_bound h hp hg hi hx)).2
  rw [worst]
  apply le_max_iff.mpr
  by_cases hv : (1-p)/2 ≤ 1-prob p G x
  · exact Or.inl hv
  · exact Or.inr (by linarith)

/-- A finite-sample version of the matching upper bound. The system-side
test need not have equal error rates on the two branches. -/
theorem worst_block_le [CompleteSpace X] (h : Reversal J) (hp : p ∈ Icc (0:ℝ) 1)
    (hf : Effect F) {x : X} (hx : ‖x‖ = 1) {δ : ℝ}
    (ha : 1-born x F ≤ δ) (hb : born (J x) F ≤ δ) :
    worst J p (block h F) x ≤ (1-p)/2 + (1+p)/2 * δ := by
  have h₁ := (hf.range x).2
  rw [hx,one_pow] at h₁
  have h₂ := (hf.range (J x)).1
  have hplus : 0 ≤ (1+p)/2 := div_nonneg (add_nonneg zero_le_one hp.1) zero_le_two
  have hminus : 0 ≤ (1-p)/2 := div_nonneg (sub_nonneg.mpr hp.2) zero_le_two
  rw [worst,block_prob h hp,block_prob_rev h hp]
  apply max_le
  · linarith only [mul_le_mul_of_nonneg_left ha hplus,mul_nonneg hminus h₂]
  · linarith only [mul_le_mul_of_nonneg_left hb hplus,mul_le_mul_of_nonneg_left h₁ hminus]

#print axioms block_invariant
#print axioms first_block
#print axioms block_effect
#print axioms block_prob
#print axioms block_prob_rev
#print axioms contrast_iff
#print axioms contrast_bound
#print axioms worst_lower
#print axioms worst_block_le
end ADM.Quantum.Reference
