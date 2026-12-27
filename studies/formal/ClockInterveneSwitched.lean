import Formal.ClockIntervenePulse

/-! The link operation is earlier than the meter delivery.
Commuting just the clock gate past that machine does not grant
it access to a local control bit or permission to act on the clocks. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

namespace Pulse
variable {X Y F B D : Type}

def bend (E : X → ℝ) (a : Bool) (x : X) := if a then wave (E x) else 1
def links (E : X → ℝ) (G : Y → ℝ) (a b : Bool) (i : Pair × X × Y) :=
  bend E a i.2.1 * bend G b i.2.2

theorem bend_unit (E : X → ℝ) (a : Bool) (x : X) :
    bend E a x * conj (bend E a x) = 1 := by cases a <;> simp [bend,wave_unit]

theorem links_unit (E : X → ℝ) (G : Y → ℝ) (a b : Bool) (i : Pair × X × Y) :
    links E G a b i * conj (links E G a b i) = 1 := by
  simp only [links,map_mul]
  rw [mul_mul_mul_comm,bend_unit,bend_unit,one_mul]

theorem split_arm (E : X → ℝ) (a : Bool) (i : Bool × X) :
    arm E a i = turn a i.1 * bend E a i.2 := by
  cases a
  · simp [turn,bend,arm]
  simp only [arm,bend,if_true,wave_add,wave_turn]

theorem split_local (E : X → ℝ) (G : Y → ℝ) (a b : Bool) (ρ : Table (Pair × X × Y)) :
    kick (localGate E G a b) ρ = set a b (kick (links E G a b) ρ) := by
  funext i j
  simp only [kick,PairTest.set,localGate,split_arm,phase,links,map_mul]
  ring

variable [Fintype X] [Fintype Y] [Fintype F] [Fintype D]

def deliver (E : X → ℝ) (G : Y → ℝ) (ρ : Table (Pair × X × Y)) (τ : Table F)
    (V : Send ((X × Y) × F) B D) (a b : Bool) :=
  emit (load (kick (links E G a b) ρ) τ) V

theorem physical [Fintype B] (E : X → ℝ) (G : Y → ℝ)
    {ρ : Table (Pair × X × Y)} (h : State ρ) {τ : Table F} (s : State τ)
    {V : Send ((X × Y) × F) B D} (v : Isometry V) (a b : Bool) :
    State (deliver E G ρ τ V a b) :=
  emit_state (load_state (valid (links_unit E G a b) h) s) v

theorem move_clock (E : X → ℝ) (G : Y → ℝ)
    (ρ : Table (Pair × X × Y)) (τ : Table F) (V : Send ((X × Y) × F) B D)
    (a b : Bool) :
    set a b (deliver E G ρ τ V a b) = emit (load (kick (localGate E G a b) ρ) τ) V := by
  rw [split_local]
  funext i j
  simp only [PairTest.set,deliver,emit,load,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

/-- Two independently chosen switches. The observers each carry out the
clock half of their own operation after the second delivery. -/
theorem equal_outputs {E : X → ℝ} {G : Y → ℝ}
    {ρ : Table (Pair × X × Y)} (s : Invariant (sumLaw energy (sumLaw E G)) ρ)
    (τ : Table F) (V : Send ((X × Y) × F) B D) :
    set true true (deliver E G ρ τ V true true) =
    set false false (deliver E G ρ τ V false false) := by
  rw [move_clock,move_clock]
  exact no_contrast s (fun x => emit (load x τ) V)

omit [Fintype F] in
theorem ignores_links [Fintype B] (E : X → ℝ) (G : Y → ℝ)
    {σ : Table Pair} {μ : Table (X × Y)} (s : State σ) (m : State μ)
    (τ : Table B) (V : Send (X × Y) B D) (a b : Bool) :
    deliver E G (tensor σ μ) (payload τ) (device V) a b = tensor σ τ := by
  have marg : left (kick (links E G a b) (tensor σ μ)) = left (tensor σ μ) := by
    funext x y
    unfold left
    refine sum_congr rfl fun i _ => ?_
    change links E G a b (x,i) * conj (links E G a b (x,i)) * _ = _
    rw [links_unit,one_mul]
  rw [deliver,from_port,marg,(marginals s m).1]
end Pulse

end ClockNetwork.Intervene.Carrier
