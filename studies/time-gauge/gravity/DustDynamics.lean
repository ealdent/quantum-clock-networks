import DustEvolution
import DustCyclic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Schrödinger solutions and polynomial approximation of the motion

There is a unique strongly differentiable history for every initial
wave. For data in the cyclic span, the exponential series uses only
repeated actions of the original generator at each finite stage.
-/

noncomputable section
namespace DustEnergy
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000
open MeasureTheory Filter
open scoped Topology

namespace Band
variable (B : Band)

def Solution (f : ℝ → B.Space) : Prop :=
  ∀ t, HasDerivAt f ((-Complex.I) • B.energy (f t)) t

theorem solution_iff (f : ℝ → B.Space) :
    B.Solution f ↔ ∀ t, f t = B.evolve t (f 0) := by
  constructor
  · intro h t
    let y (s : ℝ) := B.evolve (-s) (f s)
    have hy (s : ℝ) : HasDerivAt y 0 s := by
      have atNeg : HasDerivAt (fun r => B.evolve (-r)) (-(B.evolve (-s) * B.generator)) s := by
        have d (r : ℝ) : HasDerivAt B.evolve (B.evolve r * B.generator) r :=
          hasDerivAt_exp_smul_const _ _
        simpa only [zero_sub] using (d (0-s)).comp_const_sub 0 s
      let L := ContinuousLinearMap.restrictScalarsL ℂ B.Space B.Space ℝ ℝ
      have derivative := (L.hasFDerivAt.comp_hasDerivAt s atNeg).clm_apply (h s)
      change HasDerivAt y (-(B.evolve (-s) (B.generator (f s))) +
        B.evolve (-s) (B.generator (f s))) s at derivative
      rwa [neg_add_cancel] at derivative
    have e := is_const_of_deriv_eq_zero (fun s => (hy s).differentiableAt)
      (fun s => (hy s).deriv) t 0
    unfold y at e
    rw [neg_zero, B.evolve_zero, ContinuousLinearMap.one_apply] at e
    rw [← e, B.evolve_back]
  · intro h t
    have e : f = (fun s => B.evolve s (f 0)) := funext h
    rw [e]
    exact B.schrodinger _ _

theorem solution_unique {f g : ℝ → B.Space} (hf : B.Solution f) (hg : B.Solution g)
    (h : f 0 = g 0) : f = g := by
  funext t
  rw [(B.solution_iff f).mp hf t, (B.solution_iff g).mp hg t, h]

theorem ev_initial (v : B.Space) :
    ∃! f : ℝ → B.Space, B.Solution f ∧ f 0 = v := by
  refine ⟨fun s => B.evolve s v, ⟨fun t => B.schrodinger t v, ?_⟩, ?_⟩
  · simp only [B.evolve_zero, ContinuousLinearMap.one_apply]
  · rintro f ⟨hf,h⟩
    funext t
    rw [(B.solution_iff f).mp hf t, h]

end Band

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ψ : ℕ → W}
variable (B : Band) (hi : LinearIndependent ℂ ψ) (H : Module.End ℂ W)
  (hs : ∀ n, H (ψ n) = ψ (n + 1))

theorem encode_powers (x : Cyclic ψ) (n : ℕ) :
    encode B hi ((restricted H hs ^ n) x) = (B.energy ^ n) (encode B hi x) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, intertwines, ih, pow_succ',
      ContinuousLinearMap.mul_apply]

/-- Every term belongs to the original represented sector.
    Only the limit requires the completion. -/
theorem cyclic_series (x : Cyclic ψ) (t : ℝ) :
    HasSum (fun n : ℕ =>
      (((-Complex.I * (t : ℂ)) ^ n) / (n.factorial : ℂ)) •
        encode B hi ((restricted H hs ^ n) x))
      (B.evolve t (encode B hi x)) := by
  let ev := ContinuousLinearMap.apply ℂ B.Space (encode B hi x)
  have d := ev.hasSum (B.series t)
  refine d.congr_fun fun n => ?_
  symm
  change ((((n.factorial : ℝ)⁻¹) • (t • B.generator)^n) (encode B hi x)) = _
  rw [← Complex.coe_smul, ← Complex.coe_smul t, Band.generator, smul_smul,
    smul_pow, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    smul_smul, encode_powers, Complex.ofReal_inv, Complex.ofReal_natCast,
    mul_comm (t : ℂ), div_eq_mul_inv, mul_comm]

#print axioms Band.solution_iff
#print axioms Band.solution_unique
#print axioms Band.ev_initial
#print axioms encode_powers
#print axioms cyclic_series
end DustEnergy
