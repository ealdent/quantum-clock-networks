import Formal.ClockYield

/-!
A single spatially programmed binary challenge suffices for exact
recovery on every ring, including every odd size. The experiment uses
a known input pattern. It never selects the unknown active interval.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Circle Hands

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {i j k t u : ZMod n} {p : ZMod n → Bool} {x y : Word (graph n) Bool}

/-- The only same-colored neighbors are isolated pairs of ones. -/
def Probe (p : ZMod n → Bool) :=
  ∀ i j, (graph n).Adj i j → p i = p j →
    p i = true ∧ ∀ k, (graph n).Adj i k → p i = p k → k = j

theorem anchor (c : Probe p) (v : Valid (run (parity (graph n)) p) t x)
    (w : Valid (run (parity (graph n)) p) u y) (m : sent y = sent x)
    (s : sees x j i) (b : sees y i j) : i = t ∧ bit x i = true := by
  have e := (c i j (sees_adj b) (matching_edge v w m s b).symm)
  have h : i = t := by
    by_contra d
    obtain ⟨k,a,_⟩ := v.parent d (v.honest.cites s)
    have r := e.2 k (sees_adj a) (matching_edge v w m a (reversed_parent v w m s b a))
    subst k
    exact (v.honest.pair j i (sees_adj s) (sees_active s) (v.honest.cites s)).mp s a
  subst i
  exact ⟨rfl,(untouched v (v.honest.cites s)).trans e.1⟩

theorem perfect (c : Probe p) (v : Valid (run (parity (graph n)) p) t x) (i j : ZMod n) :
    certain p (sent x) i j ↔ sees x j i := by
  rw [certain_iff v]
  refine ⟨And.left,fun s => ⟨s,?_⟩⟩
  rintro ⟨u,y,w,m,b⟩
  have h := (anchor c v w m s b).2
  have g := (anchor c w v m.symm b s).2
  have f : bit x j = true := by rw [bit,← m]; exact g
  rw [previous v s,(c j i (sees_adj s) (matching_edge v w m s b)).1,h] at f
  contradiction

def alternating (t : ZMod n) (i : ZMod n) := decide (pos t i % 2 = 0)

theorem except_wrap (t : ZMod n) (h : alternating t i = alternating t (i+1)) :
    i+1 = t ∧ alternating t i = true := by
  rcases Circle.forward t i with e|⟨_,a⟩
  · simp [alternating,e] at h; omega
  exact ⟨((pos_zero ..).mp a).symm,by rw [h]; simp [alternating,a]⟩

theorem equal_neighbors (t : ZMod n) (g : (graph n).Adj i j)
    (h : alternating t i = alternating t j) :
    alternating t i = true ∧ ((i = t ∧ j = t-1) ∨ (i = t-1 ∧ j = t)) := by
  rcases g with rfl|rfl
  · have k := except_wrap (i := i-1) t (by rwa [sub_add_cancel,eq_comm])
    rw [sub_add_cancel] at k
    exact ⟨h.trans k.2,Or.inl ⟨k.1,congrArg (·-1) k.1⟩⟩
  have k := except_wrap t h
  exact ⟨k.2,Or.inr ⟨eq_sub_iff_add_eq.mpr k.1,k.1⟩⟩

theorem single_probe (t : ZMod n) : Probe (alternating t) := by
  intro i j g h
  obtain ⟨a,b⟩ := equal_neighbors t g h
  refine ⟨a,fun k d w => ?_⟩
  have e := (equal_neighbors t d w).2
  have m : t ≠ t-1 := by intro r; exact next_ne t (eq_sub_iff_add_eq.mp r).symm
  rcases b with ⟨l,r⟩|⟨l,r⟩ <;> rcases e with ⟨u,v⟩|⟨u,v⟩ <;> grind

theorem profiled (a : ZMod n) (v : Valid (run (parity (graph n)) (alternating a)) t x) :
    inferred (alternating a) (sent x) = (↑((active x).card - 1) : ℝ) := by
  rw [← edge_count v]
  simp only [inferred,arrowsWritten,perfect (single_probe a) v]

end ClockNetwork.Records
