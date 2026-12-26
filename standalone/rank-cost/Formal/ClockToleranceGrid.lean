import Formal.ClockToleranceScalar

/-!
Partition the d by d grid around one proposed answer.
Use the same four sums for real scores, complex matrix
elements and nonnegative squared norms.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {d : ℕ} [NeZero d]

def n (d : ℕ) := (d:ℝ)-1
def rest (x : ZMod d) := univ.erase x
variable {D : Type} [AddCommMonoid D]
variable (p : Choice d) (f : Choice d → D)
def sideA := ∑ i ∈ rest p.1, f (i,p.2)
def sideB := ∑ j ∈ rest p.2, f (p.1,j)
def sides := sideA p f + sideB p f
def remote := ∑ i ∈ rest p.1, ∑ j ∈ rest p.2, f (i,j)

theorem grid :
    ∑ q, f q = f p + sides p f + remote p f := by
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    rw [← add_sum_erase _ _ (mem_univ p.1)]
    arg 1; rw [← add_sum_erase _ _ (mem_univ p.2)]
  have s (i : ZMod d) :
      ∑ j, f (i,j) = f (i,p.2) + ∑ j ∈ rest p.2, f (i,j) :=
    (add_sum_erase univ (fun j => f (i,j)) (mem_univ p.2)).symm
  simp only [Prod.mk.eta,s,sum_add_distrib,sides,sideA,sideB,remote,rest]
  simp only [add_assoc]
  exact congrArg (f p + ·) (add_left_comm _ _ _)

theorem size_rest (x : ZMod d) : ((rest x).card:ℝ) = n d := by
  rw [rest,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
    Nat.cast_sub (NeZero.pos d),Nat.cast_one,n]

omit [NeZero d] in
theorem positive_n (d2 : 2 ≤ d) : 0 < n d :=
  sub_pos.mpr (by exact_mod_cast (show 1 < d from d2))

omit [NeZero d] in
theorem size_grid : width (n d) = (d:ℝ)^2 := by rw [width,n,sub_add_cancel]

theorem all_real : (Fintype.card (Choice d):ℝ) = (d:ℝ)^2 := by
  simp [Choice,ZMod.card,pow_two]

end ClockNetwork.Tolerance
