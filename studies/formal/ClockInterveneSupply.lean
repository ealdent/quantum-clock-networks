import Formal.ClockInterveneBoundary

/-! Use an actual energy-conserving meter delivery for the benchmark
and its stationary alternative. The idealized comparison then requires
only its two stated private operations and the local effects. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Laws
variable {A B C D X Y F U : Type} (J : Laws A B C D)
variable (E : X → ℝ) (G : Y → ℝ)

def later [Fintype X] [Fintype Y] [Fintype F] [Fintype U]
    (τ : Table F) (W : Send ((X × Y) × F) (C × D) U) (r : Table ((A × B) × X × Y)) :=
  arrange (emit (load r τ) W)

def delayed [Fintype X] [Fintype Y] [Fintype F] [Fintype U]
    (r : Table ((A × B) × X × Y)) (τ : Table F) (W : Send ((X × Y) × F) (C × D) U)
    (t : ℝ) (a b : Bool) :=
  arrange (Pulse.kick (fun i => gates J.h J.k t a b i.1)
    (emit (load (Pulse.kick (fun i => gates E G t a b i.2) r) τ) W))

variable [Fintype X] [Fintype Y]

/-- Move the clock half of the local operation to after the meter
delivery. This calculation does not assume the channel conserves energy. -/
theorem timing [Fintype F] [Fintype U] (r : Table ((A × B) × X × Y))
    (τ : Table F) (W : Send ((X × Y) × F) (C × D) U) (t : ℝ) (a b : Bool) :
    J.delayed E G r τ W t a b = later τ W (J.send E G r t a b) := by
  funext i j
  simp only [delayed,later,arrange,emit,load,send,Pulse.kick,switch,map_mul,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem marginal {ρ : Table (A × B)} {μ : Table (X × Y)} (s : State μ)
    (t : ℝ) (a b : Bool) :
    left (J.send E G (tensor ρ μ) t a b) = Pulse.kick (gates J.h J.k t a b) ρ := by
  funext i j
  calc
    _ = ∑ n, Pulse.kick (gates J.h J.k t a b) ρ i j * μ n n := by
      refine sum_congr rfl fun n _ => ?_
      simp only [send,Pulse.kick,switch,tensor,withProgram,map_mul]
      calc
        _ = (gates E G t a b n * conj (gates E G t a b n)) *
            (gates J.h J.k t a b i * conj (gates J.h J.k t a b j) * ρ i j * μ n n) := by ring
        _ = _ := by rw [gates_unit,one_mul]
    _ = _ := by rw [← mul_sum,show ∑ n, μ n n = 1 from s.one,mul_one]

variable [Fintype C] [Fintype D]

theorem direct {ρ : Table (A × B)} {μ : Table (X × Y)} (s : State μ)
    (τ : Table (C × D)) (t : ℝ) (a b : Bool) :
    J.delayed E G (tensor ρ μ) τ Pulse.pass t a b = J.showState ρ τ t a b := by
  rw [J.timing,later,Pulse.dispense,J.marginal _ _ s]
  rfl

theorem physical [Fintype A] [Fintype B] [Fintype F] [Fintype U]
    {r : Table ((A × B) × X × Y)} (s : State r) {τ : Table F} (f : State τ)
    {W : Send ((X × Y) × F) (C × D) U} (u : Isometry W) (t : ℝ) (a b : Bool) :
    State (J.delayed E G r τ W t a b) := by
  rw [J.timing]
  exact arrange_state (emit_state (load_state (Pulse.valid (J.switch_unit E G t a b) s) f) u)

end Laws

end ClockNetwork.Intervene.Visibility
