import ModularTime.AreaClockNetwork

/-! The finite upper bound only uses square roots of occupation
probabilities. Phases and rotations within each level are unrestricted.
The estimate follows from the stronger bound on vector differences. -/
noncomputable section
namespace ModularTime.Gowdy.ClockGraph
open Finset Real
set_option maxHeartbeats 1100000

variable {V H I : Type*} [Fintype V] [Fintype H] [Fintype I] (G : Network V H)
variable {F : Type*} [NormedAddCommGroup F]

def populations (x : I → V → F) (i : I) (v : V) := ‖x i v‖^2

def linkCost (x : V → F) := ∑ h, G.weight h*‖x (G.src h)-x (G.dst h)‖^2

def rootMotion (p : V → ℝ) := motion G (fun v => √(p v))

theorem population_bound (x : V → F) :
    rootMotion G (fun v => ‖x v‖^2) ≤ linkCost G x := by
  apply sum_le_sum
  intro h _
  apply mul_le_mul_of_nonneg_left _ (G.links h)
  simp only [Real.sqrt_sq (norm_nonneg _),sq_le_sq,abs_of_nonneg (norm_nonneg _)]
  exact abs_norm_sub_norm_le _ _

theorem population_trace (r : V) (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (p : I → V → ℝ) (hp : ∀ i v, 0 ≤ p i v)
    (hc : (∑ v, G.prob v * ∑ i, a i * p i v) ≤ 1)
    (hd : (∑ i, b i*rootMotion G (p i)) ≤ 1) :
    ∑ i, price G r (a i) (b i) * p i r ≤ 2 := by
  have hh : (∑ i, a i * mass G (fun v => √(p i v))) ≤ 1 := by
    unfold mass
    simp only [Real.sq_sqrt (hp _ _),mul_sum]
    rw [sum_comm]
    simpa only [mul_sum,mul_left_comm (G.prob _) (a _)] using hc
  simpa only [Real.sq_sqrt (hp _ _)] using
    trace G r ha hb (fun i v => √(p i v)) hh hd

theorem vector_trace (r : V) (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (x : I → V → F) (hc : (∑ v, G.prob v * ∑ i, a i * ‖x i v‖^2) ≤ 1)
    (hd : (∑ i, b i*linkCost G (x i)) ≤ 1) :
    ∑ i, price G r (a i) (b i) * ‖x i r‖^2 ≤ 2 :=
  population_trace G r a b ha hb (populations x) (fun _ _ => sq_nonneg _) hc
    ((sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (population_bound G (x i)) (hb i))).trans hd)

end ModularTime.Gowdy.ClockGraph
