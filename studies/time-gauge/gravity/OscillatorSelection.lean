import HalfFock

/-! # Stationary canonical response and the positive-ground selection test -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


def floorVariance (m : ℝ) := 1 / (2*m)

/-- The commutator on the reference vector, with a unit profile. The
second equation is stationarity of the symmetrized product. -/
structure Stationary {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (κ : ℝ) (q p : E) : Prop where
  comm : ⟪q,p⟫_ℂ - ⟪p,q⟫_ℂ = Complex.I
  balance : ‖p‖^2 = κ * ‖q‖^2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {κ : ℝ}
section
variable {q p : E}

/-- Unnormalized lowering combination on a single vector. -/
def lower (m : ℝ) (q p : E) := (m:ℂ) • q + Complex.I • p

namespace Stationary

variable (h : Stationary κ q p)
include h

theorem nonzero : p ≠ 0 := by
  intro hp
  have e := h.comm
  rw [hp,inner_zero_left,inner_zero_right,sub_zero] at e
  exact Complex.I_ne_zero e.symm

theorem positive : 0 < κ := by
  have e := pow_pos (norm_pos_iff.mpr h.nonzero) 2
  rw [h.balance] at e
  exact pos_of_mul_pos_left e (sq_nonneg _)

theorem uncertainty : 1/4 ≤ ‖q‖^2 * ‖p‖^2 := by
  have e := congrArg Complex.im h.comm
  rw [Complex.sub_im,Complex.I_im,←inner_conj_symm p q,Complex.conj_im] at e
  have hp : 1/2 ≤ ‖q‖ * ‖p‖ := by
    refine le_trans ?_ (norm_inner_le_norm q p (𝕜 := ℂ))
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [←mul_pow]
  nlinarith [norm_nonneg q,norm_nonneg p]

theorem lower_norm {m : ℝ} (hm : m^2 = κ) :
    ‖lower m q p‖^2 = 2*m^2*‖q‖^2 - m := by
  have e := congrArg Complex.im h.comm
  rw [Complex.sub_im,Complex.I_im,←inner_conj_symm p q,Complex.conj_im] at e
  rw [lower,norm_add_sq (𝕜 := ℂ),inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    norm_smul,norm_smul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]
  change m^2*‖q‖^2 + 2*((m:ℂ)*(Complex.I*⟪q,p⟫_ℂ)).re + ‖p‖^2 = _
  rw [Complex.re_ofReal_mul,Complex.I_mul_re,h.balance,←hm]
  linear_combination -m * e

theorem selected {m : ℝ} (hm : 0 < m) (he : m^2 = κ) :
    floorVariance m ≤ ‖q‖^2 := by
  have e := sq_nonneg ‖lower m q p‖
  rw [h.lower_norm he] at e
  rw [floorVariance,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hm
  linarith

theorem saturation {m : ℝ} (hm : 0 < m) (he : m^2 = κ) :
    ‖q‖^2 = floorVariance m ↔ lower m q p = 0 := by
  rw [←norm_eq_zero,←sq_eq_zero_iff,h.lower_norm he,floorVariance,
    eq_div_iff (by positivity)]
  constructor
  · intro hq
    linear_combination m * hq
  · intro hq
    apply mul_left_cancel₀ hm.ne'
    linear_combination hq

theorem bound : 0 < κ ∧ floorVariance (Real.sqrt κ) ≤ ‖q‖^2 :=
  ⟨h.positive,h.selected (Real.sqrt_pos.mpr h.positive) (Real.sq_sqrt h.positive.le)⟩

end Stationary
end

variable {A : Type} [AddCommGroup A] [Module ℂ A]

/-- A common invariant domain with a possibly degenerate map to a
positive Hilbert space. No continuity or irreducibility is imposed. -/
structure Pair (A E : Type) [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  J : A →ₗ[ℂ] E
  Ω : A
  X : Module.End ℂ A
  Y : Module.End ℂ A
  unit : ‖J Ω‖ = 1
  symX : ∀ x y, ⟪J (X x),J y⟫_ℂ = ⟪J x,J (X y)⟫_ℂ
  symY : ∀ x y, ⟪J (Y x),J y⟫_ℂ = ⟪J x,J (Y y)⟫_ℂ
  ccr : X (Y Ω) - Y (X Ω) = Complex.I • Ω

namespace Pair

variable (F : Pair A E)
def q := F.J (F.X F.Ω)
def p := F.J (F.Y F.Ω)

def Stable (κ : ℝ) := (⟪F.J F.Ω,F.J (F.Y (F.Y F.Ω) - (κ:ℂ) • F.X (F.X F.Ω))⟫_ℂ).re = 0

theorem comm : ⟪F.q,F.p⟫_ℂ - ⟪F.p,F.q⟫_ℂ = Complex.I := by
  rw [q,p,F.symX,F.symY,←inner_sub_right,←map_sub,F.ccr,map_smul,inner_smul_right,
    inner_self_eq_norm_sq_to_K,F.unit]
  simp

theorem stationary (h : F.Stable κ) : Stationary κ F.q F.p := by
  refine ⟨F.comm,?_⟩
  rw [Stable,map_sub,map_smul,inner_sub_right,inner_smul_right,←F.symX,←F.symY,
    Complex.sub_re,Complex.re_ofReal_mul] at h
  rw [q,p,InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact sub_eq_zero.mp h

/-- Vacuum implementation of the two normal derivations. Only the seed
and the two one-field images enter the hypotheses on the commutators. -/
structure Implements (κ : ℝ) (G : Module.End ℂ A) : Prop where
  vacuum : G F.Ω = 0
  symmetric : ∀ x y, ⟪F.J (G x),F.J y⟫_ℂ = ⟪F.J x,F.J (G y)⟫_ℂ
  position : G (F.X F.Ω) - F.X (G F.Ω) = (-Complex.I) • F.Y F.Ω
  momentum : G (F.Y F.Ω) - F.Y (G F.Ω) = (Complex.I * κ) • F.X F.Ω

def Nonnegative (G : Module.End ℂ A) := ∀ x, 0 ≤ (⟪F.J x,F.J (G x)⟫_ℂ).re

namespace Implements
variable {F : Pair A E} {G : Module.End ℂ A} (h : F.Implements κ G)
include h

theorem x : G (F.X F.Ω) = (-Complex.I) • F.Y F.Ω := by
  simpa only [h.vacuum,map_zero,sub_zero] using h.position

theorem y : G (F.Y F.Ω) = (Complex.I * κ) • F.X F.Ω := by
  simpa only [h.vacuum,map_zero,sub_zero] using h.momentum

theorem stationary : Stationary κ F.q F.p := by
  refine ⟨F.comm,?_⟩
  have e := h.symmetric (F.X F.Ω) (F.Y F.Ω)
  rw [h.x,h.y,map_smul,map_smul,inner_smul_left,inner_smul_right,map_neg,Complex.conj_I,
    neg_neg,mul_assoc] at e
  have z := congrArg Complex.re (mul_left_cancel₀ Complex.I_ne_zero e)
  rw [Complex.re_ofReal_mul] at z
  rw [q,p,InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact z

theorem ground (hg : F.Nonnegative G) {m : ℝ} (hm : 0 < m) (he : m^2 = κ) :
    ‖F.q‖^2 = floorVariance m ∧ lower m F.q F.p = 0 := by
  let Z := (m:ℂ) • F.X F.Ω + Complex.I • F.Y F.Ω
  have e : G Z = (-(m:ℂ)) • Z := by
    unfold Z
    rw [map_add,map_smul,map_smul,h.x,h.y,←he,Complex.ofReal_pow,
      smul_smul,smul_smul,←mul_assoc,Complex.I_mul_I]
    module
  have v := hg Z
  rw [e,map_smul,inner_smul_right,inner_self_eq_norm_sq_to_K] at v
  change 0 ≤ (-(m:ℂ)*(‖F.J Z‖:ℂ)^2).re at v
  rw [←Complex.ofReal_pow,←Complex.ofReal_neg,←Complex.ofReal_mul,Complex.ofReal_re] at v
  have hz : F.J Z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonneg_right v (neg_neg_of_pos hm)) (sq_nonneg _)))
  have hl : lower m F.q F.p = 0 := by
    simpa only [Z,map_add,map_smul] using hz
  exact ⟨(h.stationary.saturation hm he).mpr hl,hl⟩

end Implements
end Pair

#print axioms Stationary.uncertainty
#print axioms Stationary.bound
#print axioms Pair.stationary
#print axioms Pair.Implements.ground
end ADM.Quantum.HalfFock.Oscillator
