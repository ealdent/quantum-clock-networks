import Formal.ClockLagPowerResult

/-!
Describe a shrinking family of spacings by fixed ratios of one minus cosine. All scaled steps fit in the first quarter cycle and their sine factors retain a positive fraction of the end-step signal.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagShape
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Witness skew overlap)
open PortCut (Ordered changes candidates)
open LotFrame (Game Ticket Bank)
open LagMoment (Terms Scheme)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → BlindStep.Pattern}
variable {G : Game} {W : Mat Lab} {R : Bank G.pattern}
variable {i j a e m n k N : ℕ} {p t x y u b δ τ : ℝ}
variable {S T : Set ℝ} {l : List ℝ} {f g : ℝ → ℝ → ℝ}
open Polynomial
variable {d : I → Fin 3} {P : ℝ[X]}
open LagPower (Short curve score Guarantee)
variable {U : Set ℝ}

def step (t u : ℝ) := Real.arccos (1-PortRead.gain t*u)
def steps (U : Set ℝ) (t : ℝ) := step t '' U

theorem point (s : Short t) (h : u ∈ Set.Ioc (0:ℝ) 1) :
    Short (step t u) ∧ step t u ≤ t ∧ PortRead.gain (step t u) = PortRead.gain t * u := by
  have a := (PortRead.gains s.openStep).1
  have b := mul_pos a h.1
  have c := mul_le_of_le_one_right a.le h.2
  have w : 0 ≤ 1-PortRead.gain t*u := sub_nonneg.mpr (c.trans (LagPower.cosine s).1.2)
  have q : Short (step t u) := ⟨Real.arccos_pos.mpr (by linarith),Real.arccos_le_pi_div_two.mpr w⟩
  have z : Real.cos (step t u) = 1-PortRead.gain t*u :=
    Real.cos_arccos (by linarith) (by linarith)
  refine ⟨q,?_,by rw [PortRead.gain,z];ring⟩
  by_contra! g
  have y := Real.strictAntiOn_cos (Set.Ioo_subset_Icc_self s.openStep)
    (Set.Ioo_subset_Icc_self q.openStep) g
  unfold PortRead.gain at c z
  linarith

theorem scaled (s : Short t) (h : u ∈ Set.Ioc (0:ℝ) 1) :
    u * Real.sin t ≤ Real.sin (step t u) := by
  have j := (point s h).1.openStep
  have w := (Real.sin_pos_of_pos_of_lt_pi s.1 s.openStep.2).le
  have v := (Real.sin_pos_of_pos_of_lt_pi j.1 j.2).le
  have g (z : ℝ) : Real.sin z ^ 2 = 2*PortRead.gain z - PortRead.gain z ^ 2 := by
    rw [Real.sin_sq,PortRead.gain]
    ring
  apply (sq_le_sq₀ (mul_nonneg h.1.le w) v).mp
  rw [mul_pow,g,g,(point s h).2.2]
  have q := mul_nonneg (mul_nonneg (PortRead.gains s.openStep).1.le h.1.le) (sub_nonneg.mpr h.2)
  linear_combination 2*q

theorem factor (s : Short t) (h : u ∈ Set.Ioc (0:ℝ) 1) :
    u^2 * PortRead.factor t ≤ PortRead.factor (step t u) := by
  have a := mul_le_mul_of_nonneg_right (scaled s h)
    (mul_nonneg (PortRead.gains s.openStep).1.le h.1.le)
  simp only [PortRead.factor,(point s h).2.2,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linear_combination 2*a

end ClockNetwork.LagShape
