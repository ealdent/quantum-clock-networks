import SplitRecoveryPulse
import SplitIIDBase
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Gaussian moments and the scalar evolution of polynomial tests -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Finset Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 2500
variable {β κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {s e τ : ℕ → ℝ} {t : ℝ}
  {U : ℕ → ℝ → Slice.Pair.Op H}

/-- Fixed-order convergence, with no uniformity in k or in the test states. -/
def GaussianMoments (B : ℕ → Op β κ) (V : ℝ) : Prop :=
  ∀ (k : ℕ) (u v : Poly β κ), Tendsto (fun j => gram u (((B j)^k) v)) atTop
    (𝓝 (ADM.Split.IID.gaussian (V:ℂ) k * gram u v))

/-- The phase cancelling the scalar subtraction in the generator. -/
def phase (E r : ℝ) : ℂ := Complex.exp (-(E:ℂ) * (r:ℂ) * Complex.I)

theorem phase_norm (E r : ℝ) : ‖phase E r‖ = 1 := by
  rw [phase,Complex.norm_exp]
  simp

theorem phase_deriv (E r : ℝ) :
    HasDerivAt (phase E) (phase E r * (-(E:ℂ) * Complex.I)) r := by
  simpa only [phase,Complex.ofReal_one,mul_one] using
    (((hasDerivAt_id' r).ofReal_comp.const_mul (-(E:ℂ))).mul_const Complex.I).cexp

variable {ψ : ℕ → ℝ → H}

/-- The real phase drops out before taking any limits. -/
theorem Pulse.phase_derivative (hp : Pulse J A (fun j => e j) ψ) (hJ : Realizes J)
    {j : ℕ} (hs : 0 < s j) (u : Poly β κ) (r : ℝ) :
    HasDerivAt (fun t => phase (e j) t * ⟪J u,ψ j t⟫_ℂ)
    (-Complex.I * (s j:ℂ) * (phase (e j) r * ⟪J (rescale s A j u),ψ j r⟫_ℂ)) r := by
  refine ((phase_deriv (e j) r).mul (hp.scaled_derivative hJ hs u r)).congr_deriv ?_
  ring

/-- On r in [0,1], the time parameter is r t / sⱼ. -/
def amplitude (J : Poly β κ → H) (A : ℕ → Op β κ) (e s : ℕ → ℝ) (ψ : ℕ → ℝ → H)
    (j : ℕ) (u : Poly β κ) (t : ℝ) (k : ℕ) (r : ℝ) : ℂ :=
  phase (e j) (r * (t/s j)) *
    ⟪J (((rescale s A j)^k) u),ψ j (r * (t/s j))⟫_ℂ

theorem Pulse.amplitude_derivative (hp : Pulse J A (fun j => e j) ψ) (hJ : Realizes J)
    {j : ℕ} (hs : 0 < s j) (u : Poly β κ) (t : ℝ) (k : ℕ) (r : ℝ) :
    HasDerivAt (amplitude J A e s ψ j u t k)
      (-Complex.I * (t:ℂ) * amplitude J A e s ψ j u t (k+1) r) r := by
  have hh := (hp.phase_derivative hJ hs (((rescale s A j)^k) u) (r * (t/s j))).scomp
    (h:=fun x : ℝ => x * (t/s j)) r ((hasDerivAt_id' r).mul_const (t/s j))
  refine hh.congr_deriv ?_
  rw [one_mul,Complex.real_smul,Complex.ofReal_div,amplitude,pow_succ',Module.End.mul_apply]
  have hn := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp

#print axioms GaussianMoments
#print axioms phase
#print axioms phase_norm
#print axioms phase_deriv
#print axioms Pulse.phase_derivative
#print axioms amplitude
#print axioms Pulse.amplitude_derivative
end ADM.SplitWick.Recovery
