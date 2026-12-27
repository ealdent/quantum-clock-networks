import Formal.ClockReceipts
import Formal.ClockQuantum

/-!
A zero-based labelling by ranks is an output of the proof. Each
populated word admits a strict ordering of all its receipt arrows.
Conversely every locally consistent ranked word is populated.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

def Ranked (x : Word G B) : Prop := ∃ t : V → ℕ, ∀ i j, sees x i j → t j < t i

variable {f : Policy G B} {x : Word G B} {D : Finset V}

theorem Grow.ranked (p : Grow f D (blank G B) x) : Ranked x := by
  suffices ∃ n : ℕ, ∃ r : V → ℕ, (∀ k, r k ≤ n) ∧ ∀ i j, sees x i j → r j < r i by
    obtain ⟨_,r,_,h⟩ := this; exact ⟨r,h⟩
  induction p with
  | start => exact ⟨0,fun _ => 0,fun _ => le_rfl,fun _ _ h => (h rfl).elim⟩
  | @add y k b _ a ih =>
    obtain ⟨n,t,m,q⟩ := ih
    refine ⟨n+1,fun i => if i = k then n+1 else t i,fun i => ?_,fun i j h => ?_⟩
    all_goals dsimp only
    · split <;> first | exact le_rfl | exact Nat.le.step (m _)
    have e : j ≠ k := by rintro rfl; exact h (write_unseen f a i)
    rw [if_neg e]
    by_cases z : i = k
    · rw [if_pos z]; exact Nat.lt_succ_of_le (m j)
    rw [if_neg z]
    exact q _ _ (by unfold sees at h; rwa [slot_stable _ _ z] at h)

theorem Ranked.clear (a : Ranked x) (i : V) : Ranked (clear x i) := by
  obtain ⟨t,p⟩ := a
  refine ⟨t,fun j k h => p j k ?_⟩
  have n : j ≠ i := by rintro rfl; exact sees_active h (clear_self ..)
  unfold sees at h; rwa [slot_congr (clear_ne _ n)] at h

variable [Fintype V]

/-- Every nonempty group of occupied clocks contains one that nobody
in the group cites. Directed cycles fail this test. -/
def NoLoop (x : Word G B) : Prop :=
  ∀ S ⊆ active x, S.Nonempty → ∃ i ∈ S, ∀ j ∈ S, slot x j i = none

omit [DecidableEq V] in
theorem Ranked.noLoop (a : Ranked x) : NoLoop x := by
  obtain ⟨r,u⟩ := a
  intro S _ h
  obtain ⟨i,m,k⟩ := exists_max_image S r h
  refine ⟨i,m,fun j n => ?_⟩
  by_contra t
  exact (k j n).not_gt (u j i t)

theorem NoLoop.clear (a : NoLoop x) (i : V) : NoLoop (clear x i) := by
  intro S h k
  have outside (j : V) (m : j ∈ S) : j ≠ i :=
    fun e => mem_active.mp (h m) (by rw [e,clear_self])
  obtain ⟨l,t,b⟩ := a S (fun j m => mem_active.mpr (by
    have on := mem_active.mp (h m)
    rwa [clear_ne _ (outside j m)] at on)) k
  exact ⟨l,t,fun j q => (slot_congr (clear_ne x (outside j q)) l).trans (b j q)⟩

theorem NoLoop.build (a : NoLoop x) (h : Honest f x) : Grow f univ (blank G B) x := by
  induction x using (measure fun t : Word G B => (active t).card).wf.induction with
  | h x ih =>
    by_cases z : (active x).Nonempty
    · obtain ⟨i,k,p⟩ := a _ (Subset.refl _) z
      have last : ∀ j, slot x j i = none := by
        intro j
        by_cases t : j ∈ active x
        · exact p j t
        exact slot_none (inactive.mp t) _
      have m := h.remove (mem_active.mp k) last
      have lt : (active (ClockNetwork.clear x i)).card < (active x).card := by rw [m.size]; exact Nat.lt_succ_self _
      exact (ih _ lt (a.clear i) (h.clear last)).step (mem_univ i) m
    have b : x = blank G B := by
      funext i; exact inactive.mp fun e => z ⟨i,e⟩
    rw [b]; exact .start

theorem noLoop_iff (a : Honest f x) : NoLoop x ↔ Ranked x :=
  ⟨fun h => (h.build a).ranked,Ranked.noLoop⟩

variable [Fintype B]

theorem order_iff (f : Policy G B) (x : Word G B) :
    ground f x ≠ 0 ↔ Honest f x ∧ NoLoop x := by
  rw [populated]
  exact ⟨fun p => ⟨p.honest,p.ranked.noLoop⟩,fun h => h.2.build h.1⟩

theorem ranked_iff (f : Policy G B) (x : Word G B) :
    ground f x ≠ 0 ↔ Honest f x ∧ Ranked x := by
  rw [order_iff]
  exact and_congr_right noLoop_iff

end ClockNetwork
