import Formal.ClockToleranceEven

/-!
At each double error, the only neighbors on the trial
stripe are the two inputs with a single difference. In the
sum each point on the stripe occurs d−1 times.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (L : Model d X Y) (p : Choice d) (f : Choice d → ℝ)
theorem double (i j : ZMod d) (a : i ∈ rest p.1) (b : j ∈ rest p.2) :
    atEven L f p (i,j) =
      gain L * (f (i,p.2) + f (p.1,j) - 2*f (i,j)) := by
  have c := in_rest.mp a
  have y := in_rest.mp b
  rw [atEven,sides,sideA,sideB,sum_eq_single_of_mem i a,sum_eq_single_of_mem j b]
  · simp [amount,adjacent,Ne.symm c,Ne.symm y]
    ring
  · intro l _ h
    simp [amount,adjacent,h,Ne.symm c]
  intro l _ h
  simp [amount,adjacent,h,Ne.symm y]

theorem all_double :
    remote p (atEven L f p) =
      gain L * (n d * sides p f - 2*remote p f) := by
  have e : remote p (atEven L f p) =
    ∑ i ∈ rest p.1, ∑ j ∈ rest p.2, gain L * (f (i,p.2)+f (p.1,j)-2*f (i,j)) :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => double L p f i j hi hj
  rw [e]
  simp only [sides,sideA,sideB,remote,← mul_sum,sum_sub_distrib,sum_add_distrib,
    sum_const,nsmul_eq_mul,size_rest]
  ring

end ClockNetwork.Tolerance
