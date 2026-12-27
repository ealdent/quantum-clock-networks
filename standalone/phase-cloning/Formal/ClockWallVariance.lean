import Formal.ClockWallOrbits

/-!
Decompose the complex position and color wave into independent cycles.
Removing the mean on each cycle controls the distance to the full space
of zero-energy amplitudes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [NeZero q]

abbrev Labels (n q : ℕ) := ZMod (n.gcd q) → ℂ
def strands (v : Index n q → ℂ) (a : ZMod (n.gcd q)) (j : ZMod (n.lcm q)) :=
  v (orbits n q (a,j))
def repeatAt (g : Labels n q) (r : Index n q) := g (sector r)
def means (v : Index n q → ℂ) (a : ZMod (n.gcd q)) := avg (strands v a)

variable (v : Index n q → ℂ)

theorem norm_strands : weight v = ∑ a, weight (strands v a) := by
  rw [weight,← Equiv.sum_comp (orbits n q) (fun r => Complex.normSq (v r)),Fintype.sum_prod_type]
  rfl

theorem subtraction (g : Labels n q) (a : ZMod (n.gcd q)) :
    strands (fun r => v r - repeatAt g r) a = fun j => strands v a j - g a := by
  funext j
  exact congrArg (fun x => strands v a j - g x) (label (a,j))

theorem kinetic_strands : kinetic v = ∑ a, weight (grad (strands v a)) := by
  rw [kinetic,norm_strands]
  refine sum_congr rfl fun a _ => ?_
  simp only [weight,strands,grad,delta,predecessor]

theorem stationary (g : Labels n q) : kinetic (repeatAt g) = 0 := by
  have a (k) : strands (repeatAt g) k = fun _ => g k :=
    funext fun j => congrArg g (label (k,j))
  simp [kinetic_strands,a,weight,grad]

theorem repeated_value (g : Labels n q) (a : ZMod (n.gcd q)) (j : ZMod (n.lcm q)) :
    repeatAt g (orbits n q (a,j)) = g a := congrArg g (label (a,j))

theorem variance [Fact (2 < n)] :
    weight (fun r => v r - repeatAt (means v) r) ≤
      (baseRate (n.lcm q))⁻¹ * kinetic v := by
  rw [norm_strands,kinetic_strands,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [subtraction]
  exact blank_variance _

theorem fixed_iff [Fact (2 < n)] : kinetic v = 0 ↔ ∃ g : Labels n q, v = repeatAt g := by
  constructor
  · intro z
    have a := variance v
    rw [z,mul_zero] at a
    have k := (sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
      (a.antisymm (positive _))
    exact ⟨means v,funext fun r => sub_eq_zero.mp
      (Complex.normSq_eq_zero.mp (k r (mem_univ r)))⟩
  rintro ⟨g,rfl⟩; exact stationary g

end ClockNetwork.Wall
