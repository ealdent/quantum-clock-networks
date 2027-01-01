import SplitSqueezeBand

/-! # Uniform mass control at any field amplitude -/
noncomputable section
namespace ADM.Split.Squeeze.Band
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
open Cost
variable {j : ℕ}

def density (n : ℕ) (d : ℝ) := d^2 * count n

def budget (n : ℕ) (d : ℝ) (a : ℕ) := density n d * (1 + density n d ^ a)

def size (n : ℕ) (d r : ℝ) :=
  cost n d * (1 + density n d ^ 3) + kineticCost n d r * (1 + density n d ^ 4)

theorem density_nonneg (n : ℕ) (d : ℝ) : 0 ≤ density n d :=
  mul_nonneg (sq_nonneg d) (count_pos n).le

theorem budget_nonneg (n : ℕ) (d : ℝ) (a : ℕ) : 0 ≤ budget n d a := by
  have := density_nonneg n d
  unfold budget
  positivity

theorem power_bound (j : ℕ) (d : ℝ) {a k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 2*(a+1)) :
    |(d * Cloud.t j)^k| ≤ budget (W.index j) d a := by
  let x := |d * Cloud.t j|
  let D := density (W.index j) d
  have hp : 0 ≤ x := abs_nonneg _
  have hD : 0 ≤ D := density_nonneg _ _
  have hx : x^2 ≤ D := by
    have h : Cloud.t j ^ 2 = count (W.index j)/2 := Wave.Cube.siteScale_sq _
    dsimp [x,D,density]
    rw [sq_abs,mul_pow,h]
    nlinarith [mul_nonneg (sq_nonneg d) (count_pos (W.index j)).le]
  rw [abs_pow]
  change x^k ≤ D * (1 + D^a)
  rw [mul_add,mul_one,←pow_succ']
  rcases le_total x 1 with h|h
  · exact ((pow_le_pow_of_le_one hp h hk).trans hx).trans
      (le_add_of_nonneg_right (by positivity))
  refine (pow_le_pow_right₀ h hk').trans ?_
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by positivity) hx (a+1)).trans (le_add_of_nonneg_left hD)

theorem tail_mass (d : ℝ) (a : ℕ) {P : Piece j} (h : P.Degree (2*(a+1))) :
    mass (tail j d (2*(a+1)) P) ≤ budget (W.index j) d a * (2^(2*(a+1)) * mass P) := by
  have hl : P.On (fun l => l.length ≤ 2*(a+1)) := fun i hi _ => h i hi
  rw [tail,mass_collect]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (degree_mass_sum hl (diagStep _) flat_bound) (budget_nonneg _ _ _))
  rw [Finset.mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (s:=Ico 2 (2*(a+1)+1)) (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
    (fun i _ _ => mul_nonneg (budget_nonneg _ _ _) (mass_nonneg _)))
  refine sum_le_sum fun k hk => ?_
  rw [mass_scale]
  exact mul_le_mul_of_nonneg_right
    (power_bound j d (mem_Ico.mp hk).1 (Nat.lt_succ_iff.mp (mem_Ico.mp hk).2))
    (mass_nonneg _)

#print axioms density_nonneg
#print axioms budget_nonneg
#print axioms power_bound
#print axioms tail_mass

end ADM.Split.Squeeze.Band
