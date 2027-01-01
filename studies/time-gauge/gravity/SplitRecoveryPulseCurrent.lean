import SplitRecoveryPulseLimit
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # A scalar test whose time derivative is independent of the phase shift -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
variable {β κ : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {B : Wave.Form β κ}
  {s : ℕ → ℝ} {z : ℕ → ℂ} {ψ : ℕ → ℝ → H} {C : ℝ} {e : ℕ → ℝ}

def current (p q x : H) := (⟪p,x⟫_ℂ * conj ⟪q,x⟫_ℂ).im
def rate (p q r x : H) := (⟪p,x⟫_ℂ * conj ⟪r,x⟫_ℂ - ⟪q,x⟫_ℂ * conj ⟪q,x⟫_ℂ).re

theorem rate_continuous (p q r : H) : Continuous (rate p q r) := by
  unfold rate
  exact Complex.continuous_re.comp
    (((continuous_const.inner continuous_id).mul
      (Complex.continuous_conj.comp (continuous_const.inner continuous_id))).sub
    ((continuous_const.inner continuous_id).mul
      (Complex.continuous_conj.comp (continuous_const.inner continuous_id))))

private theorem cancel (a b c : ℂ) (t d : ℝ) :
    (-Complex.I * ((t:ℂ) * b - (d:ℂ) * a) * conj b +
      a * conj (-Complex.I * ((t:ℂ) * c - (d:ℂ) * b))).im =
      t * (a * conj c - b * conj b).re := by
  rw [show -Complex.I * ((t:ℂ) * b - (d:ℂ) * a) * conj b +
      a * conj (-Complex.I * ((t:ℂ) * c - (d:ℂ) * b)) =
      Complex.I * ((t:ℂ) * (a * conj c - b * conj b)) by
        simp only [map_mul,map_neg,map_sub,Complex.conj_I,Complex.conj_ofReal]
        ring,Complex.I_mul_im,Complex.re_ofReal_mul]

theorem Pulse.scaled_derivative (hp : Pulse J A (fun j => e j) ψ) (hJ : Realizes J)
    {j : ℕ} (hs : 0 < s j) (u : Poly β κ) (t : ℝ) :
    HasDerivAt (fun r => ⟪J u,ψ j r⟫_ℂ) (-Complex.I *
      ((s j:ℂ) * ⟪J (rescale s A j u),ψ j t⟫_ℂ - (e j:ℂ) * ⟪J u,ψ j t⟫_ℂ)) t := by
  have hn := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [rescale,LinearMap.smul_apply,hJ.scale_test,map_inv₀,Complex.conj_ofReal,
    ←mul_assoc,mul_inv_cancel₀ hn,one_mul]
  exact hp.test j u t

theorem Pulse.current_derivative (hp : Pulse J A (fun j => e j) ψ) (hJ : Realizes J)
    {j : ℕ} (hs : 0 < s j) (u : Poly β κ) (t : ℝ) :
    HasDerivAt (fun r => current (J u) (J (rescale s A j u)) (ψ j r))
      (s j * rate (J u) (J (rescale s A j u))
        (J ((rescale s A j * rescale s A j) u)) (ψ j t)) t := by
  have hd := (hp.scaled_derivative hJ hs (rescale s A j u) t).inner ℂ
    (hp.scaled_derivative hJ hs u t)
  simp only [RCLike.inner_apply] at hd
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv (cancel _ _ _ _ _)

theorem Pulse.current_integral (hp : Pulse J A (fun j => e j) ψ) (hJ : Realizes J)
    {j : ℕ} (hs : 0 < s j) (u : Poly β κ) (a b : ℝ) :
    s j * (∫ t in a..b, rate (J u) (J (rescale s A j u))
      (J ((rescale s A j * rescale s A j) u)) (ψ j t)) =
    current (J u) (J (rescale s A j u)) (ψ j b) -
      current (J u) (J (rescale s A j u)) (ψ j a) := by
  rw [←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hp.current_derivative hJ hs u t)
    ((((rate_continuous _ _ _).comp (hp.continuous j)).intervalIntegrable _ _).const_mul _)

#print axioms current
#print axioms rate
#print axioms rate_continuous
#print axioms Pulse.scaled_derivative
#print axioms Pulse.current_derivative
#print axioms Pulse.current_integral
end ADM.SplitWick.Recovery
