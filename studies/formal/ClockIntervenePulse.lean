import Formal.ClockInterveneReadLinks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Two private switches at the handoff, without a meter on either link.
Each observer can apply a calibrated phase to their own clock and link.
The two local gates together are a function of total energy. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

namespace Pulse
variable {X Y T : Type}

def wave (e : ℝ) : ℂ := exp ((Real.pi / 2 : ℂ) * I * e)

theorem wave_add (e f : ℝ) : wave (e+f) = wave e * wave f := by
  simp only [wave,ofReal_add,mul_add,exp_add]

theorem wave_unit (e : ℝ) : wave e * conj (wave e) = 1 := by
  unfold wave
  rw [← exp_conj, ← exp_add]
  simp [map_div₀,map_ofNat]

theorem wave_turn (b : Bool) : wave (charge b) = turn true b := by
  cases b <;> simp [wave,charge,turn,exp_pi_div_two_mul_I]

/-- A diagonal unitary acts by the same phase on an entire local energy space. -/
def kick (u : T → ℂ) (ρ : Table T) : Table T :=
  fun i j => u i * conj (u j) * ρ i j

theorem valid [Fintype T] {u : T → ℂ} (k : ∀ i, u i * conj (u i) = 1)
    {ρ : Table T} (h : State ρ) : State (kick u ρ) := by
  constructor
  · simpa only [total,kick,k,one_mul] using h.one
  obtain ⟨D,inst,v,g⟩ := h.gram
  refine ⟨D,inst,fun i j => u i * v i j,?_⟩
  intro i j
  simp only [kick,g i j,mul_sum,map_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem reversible {u : T → ℂ} (k : ∀ i, u i * conj (u i) = 1)
    (ρ : Table T) : kick (fun i => conj (u i)) (kick u ρ) = ρ := by
  funext i j
  simp only [kick,starRingEnd_apply,star_star]
  calc
    _ = (u i * conj (u i)) * (u j * conj (u j)) * ρ i j := by
      simp only [starRingEnd_apply]; ring
    _ = _ := by rw [k,k,one_mul,one_mul]

theorem fixed_state {H : T → ℝ} {ρ : Table T} (h : Invariant H ρ) :
    kick (wave ∘ H) ρ = ρ := by
  funext i j
  by_cases z : H i = H j
  · simp only [kick,Function.comp_apply,z,wave_unit,one_mul]
  simp [kick,h _ _ z]

def arm (E : X → ℝ) (a : Bool) (i : Bool × X) : ℂ :=
  if a then wave (charge i.1 + E i.2) else 1

theorem arm_unit (E : X → ℝ) (a : Bool) (i : Bool × X) :
    arm E a i * conj (arm E a i) = 1 := by
  cases a <;> simp [arm,wave_unit]

/-- The first control uses no state or setting from the second site. -/
def localGate (E : X → ℝ) (G : Y → ℝ) (a b : Bool) (i : Pair × X × Y) :=
  arm E a (i.1.1,i.2.1) * arm G b (i.1.2,i.2.2)

theorem unitary (E : X → ℝ) (G : Y → ℝ) (a b : Bool) (i : Pair × X × Y) :
    localGate E G a b i * conj (localGate E G a b i) = 1 := by
  simp only [localGate,map_mul]
  rw [mul_mul_mul_comm,arm_unit,arm_unit,one_mul]

theorem together (E : X → ℝ) (G : Y → ℝ) :
    localGate E G true true = wave ∘ sumLaw energy (sumLaw E G) := by
  funext i
  simp only [localGate,arm,if_true,Function.comp_apply,energy,sumLaw,← wave_add]
  congr 1
  ring

/-- This holds for every common downstream response, with or without
further interaction, when there is no second copy of a setting available. -/
theorem no_contrast {E : X → ℝ} {G : Y → ℝ} {ρ : Table (Pair × X × Y)}
    (h : Invariant (sumLaw energy (sumLaw E G)) ρ)
    {R : Type} (f : Table (Pair × X × Y) → R) :
    f (kick (localGate E G true true) ρ) = f (kick (localGate E G false false) ρ) := by
  have off : kick (localGate E G false false) ρ = ρ := by
    funext i j
    simp [kick,localGate,arm]
  rw [off,together,fixed_state h]
end Pulse

end ClockNetwork.Intervene.Carrier
