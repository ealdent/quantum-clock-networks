import ClockFlow.SnapshotImprove

/-! For each mark in a conserved sector the square of matching
pairs and the square omitting that mark differ by a fixed amount. -/
noncomputable section
namespace ClockFlow.Snapshot
open Finset
variable {I E B : Type*} [Fintype I] {p : I → ℝ} {d : I → E} {b : I → B}
  {w v : I → I → ℝ} {i j k l : I}
variable {A C S : Finset I}

def mass (p : I → ℝ) (A : Finset I) := ∑ i ∈ A, p i
def box (w : I → I → ℝ) (A C : Finset I) := ∑ i ∈ A, ∑ j ∈ C, w i j

theorem Law.box_nonneg (a : Law d p w) (A C : Finset I) : 0≤box w A C :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => a.pos i j

omit [Fintype I] in
theorem witness (h : 0<box w A C) :
    ∃ i ∈ A, ∃ j ∈ C, 0<w i j := by
  by_contra! t
  apply h.not_ge
  exact sum_nonpos fun i k => sum_nonpos fun j l => t i k j l

omit [Fintype I] in
theorem box_swap (a : unordered w) (A C : Finset I) : box w A C=box w C A := by
  rw [box,box,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => a j i

omit [Fintype I] in
theorem box_split [DecidableEq I] (h : A ⊆ S) (w : I → I → ℝ) (C : Finset I) :
    box w S C=box w A C+box w (S \ A) C := by
  rw [box,box,box,add_comm,sum_sdiff h]

def sector [DecidableEq E] (d : I → E) (e : E) := univ.filter fun i => d i=e

variable [DecidableEq E] {e : E}

theorem Law.sector_box (a : Law d p w) (h : A ⊆ sector d e) :
    box w A (sector d e)=mass p A := by
  apply sum_congr rfl
  intro i y
  rw [← a.row]
  apply sum_subset (subset_univ _)
  intro j _ n
  have t : d i=e := (mem_filter.mp (h y)).2
  exact a.keep i j (fun z => n (mem_filter.mpr ⟨mem_univ _,z.symm.trans t⟩))

theorem Law.balance [DecidableEq I] (a : Law d p w) (r : unordered w)
    (h : A ⊆ sector d e) :
    box w A A = 2*mass p A-mass p (sector d e)+box w (sector d e \ A) (sector d e \ A) := by
  have x := a.sector_box h
  have y := a.sector_box (Subset.refl (sector d e))
  rw [box_swap r,box_split h] at x
  rw [box_split h,box_swap r A (sector d e),box_swap r (sector d e \ A) (sector d e),
    box_split h,box_split h,box_swap r A (sector d e \ A)] at y
  linarith

end ClockFlow.Snapshot
