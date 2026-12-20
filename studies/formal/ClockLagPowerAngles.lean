import Formal.ClockLagPowerLow

/-!
Explicit bounds on the sine, cosine deficit and the triple factor over the first quarter cycle. These estimates keep powers of the physical angle in the final probability inequalities.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagPower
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

def Short (t : ℝ) := t ∈ Set.Ioc (0:ℝ) (π/2)

theorem Short.openStep (h : Short t) : t ∈ Set.Ioo (0:ℝ) π :=
  ⟨h.1,by linarith [h.2,Real.pi_pos]⟩

theorem sine (h : Short t) : t/2 ≤ Real.sin t ∧ Real.sin t ≤ t := by
  have r : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
  constructor
  · rw [div_eq_mul_one_div,mul_comm]
    exact (mul_le_mul_of_nonneg_right r h.1.le).trans (Real.mul_le_sin h.1.le h.2)
  exact Real.sin_le h.1.le

theorem cosine (h : Short t) :
    PortRead.gain t ∈ Set.Icc (0:ℝ) 1 ∧ t^2/8 ≤ PortRead.gain t ∧ PortRead.gain t ≤ t^2 := by
  have v : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [h.1,Real.pi_pos],h.2⟩
  have p := (PortRead.gains h.openStep).1
  refine ⟨⟨p.le,by unfold PortRead.gain;linarith⟩,?_⟩
  have r : 0 ≤ t/2 := by linarith [h.1]
  have x := (sine h).1
  have a := (sq_le_sq₀ r (r.trans x)).mpr x
  have b := (sq_le_sq₀ (r.trans x) h.1.le).mpr (sine h).2
  unfold PortRead.gain at *
  constructor
  · nlinarith [sq_nonneg (1-Real.cos t),Real.sin_sq_add_cos_sq t]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem scale (h : Short t) : t^3/16 ≤ BlindCost.scale t ∧ BlindCost.scale t ≤ t^3 := by
  obtain ⟨a,b⟩ := sine h
  obtain ⟨j,c,d⟩ := cosine h
  unfold BlindCost.scale
  have g : 0 ≤ t/2 := by linarith [h.1]
  constructor
  · exact le_trans (by apply le_of_eq;ring)
      (mul_le_mul a c (by positivity) (g.trans a))
  exact (mul_le_mul b d j.1 h.1.le).trans (le_of_eq (by ring))

theorem attenuation (h : Short t) (j : ℕ) :
    (1 / (16 * 8^j)) * t^(2*j+3) ≤ BlindCost.scale t * PortRead.gain t ^ j ∧
    BlindCost.scale t * PortRead.gain t ^ j ≤ t^(2*j+3) := by
  rw [pow_add,pow_mul]
  obtain ⟨c,d⟩ := scale h
  obtain ⟨q,a,b⟩ := cosine h
  have r := (BlindCost.scale_pos h.openStep).le
  constructor
  · refine le_trans ?_ (mul_le_mul c (pow_le_pow_left₀ (by positivity) a j)
      (by positivity) r)
    rw [div_pow]
    apply le_of_eq
    ring
  exact (mul_le_mul d (pow_le_pow_left₀ q.1 b j) (pow_nonneg q.1 j)
    (pow_nonneg h.1.le _)).trans (mul_comm _ _).le

end ClockNetwork.LagPower
