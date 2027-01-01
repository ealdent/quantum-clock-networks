import TorusReferenceBase

/-! # A qubit with tunable orientation and compression of joint effects -/
noncomputable section
namespace ADM.Quantum.Reference
open scoped InnerProductSpace ComplexConjugate
open Set
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {J : X ≃ₗᵢ[ℝ] X} {F : X →L[ℂ] X} {p : ℝ}
set_option maxHeartbeats 640000

variable {G : Two X →L[ℂ] Two X}

def plus (p : ℝ) := Real.sqrt ((1+p)/2)
def minus (p : ℝ) := Real.sqrt ((1-p)/2)

theorem squares (hp : p ∈ Icc (0:ℝ) 1) :
    plus p^2 = (1+p)/2 ∧ minus p^2 = (1-p)/2 :=
  ⟨Real.sq_sqrt (half_pos (add_pos_of_pos_of_nonneg one_pos hp.1)).le,
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hp.2) zero_le_two)⟩

def prepare (p : ℝ) (x : X) : Two X := join ((plus p:ℂ) • x) ((minus p:ℂ) • x)

def prob (p : ℝ) (G : Two X →L[ℂ] Two X) (x : X) := born (prepare p x) G

def worst (J : X ≃ₗᵢ[ℝ] X) (p : ℝ) (G : Two X →L[ℂ] Two X) (x : X) :=
  max (1-prob p G x) (prob p G (J x))

theorem prepare_norm (hp : p ∈ Icc (0:ℝ) 1) (x : X) : ‖prepare p x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [prepare,join_norm_sq,norm_smul,norm_smul,mul_pow,mul_pow,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,(squares hp).1,(squares hp).2]
  ring

theorem prepare_swap (h : Reversal J) (p : ℝ) (x : X) :
    J₂ J (prepare p (J x)) = join ((minus p:ℂ) • x) ((plus p:ℂ) • x) := by
  rw [prepare,J₂_join,h.anti,h.anti,Complex.conj_ofReal,Complex.conj_ofReal,h.inv]

theorem prepare_overlap (h : Reversal J) (hp : p ∈ Icc (0:ℝ) 1) (x : X) :
    ⟪prepare p x,J₂ J (prepare p (J x))⟫_ℂ =
      (Real.sqrt (1-p^2) : ℂ) * ⟪x,x⟫_ℂ := by
  have he : Real.sqrt (1-p^2) = 2*plus p*minus p := by
    have hs : 0 ≤ 2*plus p*minus p := by unfold plus minus; positivity
    have hh : (2*plus p*minus p)^2 = 1-p^2 := by
      rw [mul_pow,mul_pow,(squares hp).1,(squares hp).2]
      ring
    rw [← hh,Real.sqrt_sq hs]
  rw [prepare_swap h,prepare,join_inner,inner_smul_left,inner_smul_right,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.conj_ofReal,he]
  push_cast
  ring

/-- First diagonal block, with no restriction on the off-diagonal blocks. -/
def first (G : Two X →L[ℂ] Two X) : X →L[ℂ] X :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ X X
  (ContinuousLinearMap.fst ℂ X X).comp (e.toContinuousLinearMap.comp
    (G.comp (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ X X))))

theorem first_apply (G : Two X →L[ℂ] Two X) (x : X) :
    first G x = (G (join x 0)).ofLp.1 := rfl

theorem first_born (G : Two X →L[ℂ] Two X) (x : X) :
    born x (first G) = born (join x 0) G := by
  rw [born,first_apply,born,WithLp.prod_inner_apply]
  simp only [join,WithLp.ofLp_toLp,inner_zero_left,add_zero]

theorem Effect.first [CompleteSpace X] (hg : Effect G) : Effect (Reference.first G) := by
  constructor
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    have hh : ⟪G (join x 0),join y 0⟫_ℂ = ⟪join x 0,G (join y 0)⟫_ℂ :=
      hg.sa.isSymmetric _ _
    simp only [WithLp.prod_inner_apply,join,WithLp.ofLp_toLp,inner_zero_left,
      inner_zero_right,add_zero] at hh
    exact hh
  · intro x
    rw [first_born]
    simpa only [join_norm_sq,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
      using hg.range (join x 0)

theorem swap_difference (F : X →L[ℂ] X) (v w : X) (a b : ℝ) :
    born ((a:ℂ) • v + (b:ℂ) • w) F - born ((b:ℂ) • v + (a:ℂ) • w) F =
      (a^2-b^2) * (born v F - born w F) := by
  simp only [born,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,Complex.mul_re,Complex.add_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem join_expansion (a b : ℂ) (x : X) :
    join (a • x) (b • x) = a • join x 0 + b • join 0 x := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ X X).injective
  rw [map_add,map_smul,map_smul]
  change (a • x,b • x) = a • (x,(0:X)) + b • ((0:X),x)
  simp

/-- Off-diagonal interference cancels from the signed contrast for every
invariant operator, including all joint effects. -/
theorem contrast (h : Reversal J) (hp : p ∈ Icc (0:ℝ) 1)
    (hg : Invariant J G) (x : X) :
    prob p G x - prob p G (J x) =
      p * (born x (first G) - born (J x) (first G)) := by
  rw [prob,prob,← hg.born_eq (prepare p (J x)),prepare_swap h,prepare,
    join_expansion,join_expansion,swap_difference,(squares hp).1,(squares hp).2,
    first_born,first_born,← hg.born_eq (join (J x) 0),J₂_join,map_zero,h.inv]
  ring

#print axioms squares
#print axioms prepare_norm
#print axioms prepare_overlap
#print axioms first_born
#print axioms Effect.first
#print axioms swap_difference
#print axioms contrast
end ADM.Quantum.Reference
