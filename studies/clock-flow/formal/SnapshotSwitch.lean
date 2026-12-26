import ClockFlow.SnapshotMin

/-! Exchange a small amount between two occupied pairs to preserve
all row and column sums. Only one conserved sector is involved. -/
noncomputable section
namespace ClockFlow.Snapshot
open Finset
variable {I E B : Type*} [Fintype I] {p : I → ℝ} {d : I → E} {b : I → B}
  {w v : I → I → ℝ} {i j k l : I}

variable [DecidableEq I] {r : ℝ}

def point (i j : I) (r : ℝ) (x y : I) := if i=x ∧ j=y then r else 0

def exchange (w : I → I → ℝ) (i j k l : I) (r : ℝ) (x y : I) :=
  w x y - point i j r x y - point k l r x y + point i l r x y + point k j r x y

theorem point_row (i j x : I) (r : ℝ) :
    ∑ y, point i j r x y=if i=x then r else 0 := by
  by_cases h : i=x <;> simp [point,h]

theorem point_col (i j y : I) (r : ℝ) :
    ∑ x, point i j r x y=if j=y then r else 0 := by
  by_cases h : j=y <;> simp [point,h]

omit [Fintype I] in
theorem point_keep {x y : I} (s : d i=d j) (n : d x≠d y) :
    point i j r x y=0 := by
  apply if_neg
  rintro ⟨rfl,rfl⟩
  exact n s

theorem Law.exchange_ok (a : Law d p w) (ik : i≠k)
    (s : d i=d j) (t : d k=d l) (u : d i=d k)
    (m : 0≤r) (h : r≤w i j) (g : r≤w k l) : Law d p (exchange w i j k l r) := by
  constructor
  · intro x y
    have z (a b : I) : 0≤point a b r x y := by unfold point; split <;> first | exact m | exact le_rfl
    apply add_nonneg _ (z k j)
    apply add_nonneg _ (z i l)
    by_cases b : i=x ∧ j=y
    · obtain ⟨rfl,rfl⟩ := b
      simp [point,Ne.symm ik,sub_nonneg.mpr h]
    by_cases c : k=x ∧ l=y
    · obtain ⟨rfl,rfl⟩ := c
      simp [point,ik,sub_nonneg.mpr g]
    simp [point,b,c,a.pos]
  · intro x
    simp only [exchange,sum_add_distrib,sum_sub_distrib,point_row,a.row]
    ring
  · intro y
    simp only [exchange,sum_add_distrib,sum_sub_distrib,point_col,a.col]
    ring
  intro x y n
  simp only [exchange,a.keep _ _ n,point_keep s n,point_keep t n,
    point_keep (u.trans t) n,point_keep (u.symm.trans s) n,sub_zero,add_zero]

end ClockFlow.Snapshot
