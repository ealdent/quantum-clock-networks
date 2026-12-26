import ClockFlow.SnapshotBox

/-! Every label has a minimum forced agreement. One symmetric
law attains all those minima at the same time. -/
noncomputable section
namespace ClockFlow.Snapshot
open Finset
variable {I E B : Type*} [Fintype I] {p : I → ℝ} {d : I → E} {b : I → B}
  {w v : I → I → ℝ} {i j k l : I}
variable {A C S : Finset I}
variable [DecidableEq E] [DecidableEq B] {e : E} {r : B}

def part (d : I → E) (b : I → B) (e : E) (r : B) :=
  (sector d e).filter fun i => b i=r

def forced (d : I → E) (b : I → B) (p : I → ℝ) (e : E) (r : B) :=
  max 0 (2*mass p (part d b e r)-mass p (sector d e))

theorem Law.floor (a : Law d p w) (b : I → B) (e : E) (r : B) :
    forced d b p e r ≤ box w (part d b e r) (part d b e r) := by
  classical
  let A := part d b e r
  let v := mix (1/2) w (fun i j => w j i)
  have y : Law d p v := a.mix_ok a.flip (by constructor <;> norm_num)
  have z : unordered v := by intro i j; unfold v mix; ring
  have q : box v A A = box w A A := by
    have g : (∑ i ∈ A, ∑ j ∈ A, w j i)=box w A A := sum_comm
    simp only [box,v,mix,sum_add_distrib,← mul_sum]
    rw [g]
    unfold box
    ring
  have k := y.balance z (show A ⊆ sector d e from filter_subset _ _)
  refine max_le (a.box_nonneg _ _) ?_
  change 2*mass p A-mass p (sector d e) ≤ box w A A
  rw [← q,k]
  exact le_add_of_nonneg_right (y.box_nonneg _ _)

theorem optimal_corner [DecidableEq I] (a : Law d p w)
    (m : ∀ v, Law d p v → mean w (equalMark b) ≤ mean v (equalMark b))
    (x : 0<box w (part d b e r) (part d b e r)) :
    box w (sector d e \ part d b e r) (sector d e \ part d b e r)=0 := by
  obtain ⟨i,p,j,q,t⟩ := witness x
  apply le_antisymm _ (a.box_nonneg _ _)
  by_contra! g
  obtain ⟨k,y,l,z,h⟩ := witness g
  simp only [mem_sdiff,part,sector,mem_filter,mem_univ,true_and] at p q y z
  have u := one_side a m t h (p.1.trans y.1.symm) (p.2.trans q.2.symm)
  rcases u with u|u
  · exact z.2 ⟨z.1,u.symm.trans p.2⟩
  exact y.2 ⟨y.1,u.trans q.2⟩

theorem attain_all (d : I → E) (b : I → B) (h : ∀ i, 0≤p i) :
    ∃ w, Law d p w ∧ unordered w ∧ ∀ e r,
      box w (part d b e r) (part d b e r)=forced d b p e r := by
  classical
  obtain ⟨w,a,u,m⟩ := optimal d p h (symmetric_mark b)
  refine ⟨_,a,u,fun e r => le_antisymm ?_ (a.floor b e r)⟩
  by_cases t : 0<box w (part d b e r) (part d b e r)
  · rw [a.balance u (show part d b e r ⊆ sector d e from filter_subset _ _),
      optimal_corner a m t,add_zero]
    exact le_max_right _ _
  exact (not_lt.mp t).trans (le_max_left _ _)

end ClockFlow.Snapshot
