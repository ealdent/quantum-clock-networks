import Formal.ClockOverlapWindowSpacing

/-! Exact minimum length of the hardest local window, preserving
the old set of physical pairs with all pad assignments. -/
noncomputable section
namespace ClockNetwork.Overlap.Window
open Resident Wire
open Pair (Row)
open RingPair (Admitted atCell)
open Resident.Ring (Mask Good back ahead bad gate)
variable {n w : ℕ} {s : Fin n} {r t : Row n}

theorem contains (u : 3 ≤ w) (s : Fin n) :
    covers w s s ∧ covers w s (ahead s) ∧ covers w s (ahead (ahead s)) := by
  simp only [covers,ahead]
  split_ifs <;> omega

theorem projections {x y : Word n} {i : Fin n} (p : x.cell i = y.cell i) :
    x.flags i = y.flags i ∧ x.left i = y.left i ∧ x.right i = y.right i := by
  simp only [Word.cell,Prod.mk.injEq] at p
  exact ⟨p.1,p.2.2.2.2.1,p.2.2.2.2.2.1⟩

theorem rung (u : 3 ≤ w) (e : Agree w s r t) :
    atCell r (ahead s) ↔ atCell t (ahead s) := by
  obtain ⟨a,b,c⟩ := contains u s
  obtain ⟨p,q⟩ := e _ a
  obtain ⟨l,m⟩ := e _ b
  have f := (projections (e _ c).1).1
  obtain ⟨x,k,d⟩ := projections l
  obtain ⟨y,j,g⟩ := projections m
  simp only [atCell,Pair.split,gate,bad,Ring.back_ahead,l,m,x,y,k,d,j,g,f,
    (projections p).1,(projections q).1]

def inspect (w : ℕ) (s : Fin n) (r : Row n) := atCell r (ahead s) ∧
  ∀ i, covers w s i → mismatch r s → mismatch r i → s = i

theorem depends (u : 3 ≤ w) (e : Agree w s r t) (z : inspect w s r) : inspect w s t := by
  have same (i : Fin n) (p : covers w s i) : mismatch r i ↔ mismatch t i := by
    rw [mismatch,mismatch,(projections (e _ p).1).1,(projections (e _ p).2).1]
  exact ⟨(rung u e).mp z.1,fun i l k j =>
    z.2 i l ((same s (contains u s).1).mpr k) ((same i l).mpr j)⟩

theorem enough (h : 2 ≤ n) (u : 3 ≤ w) (k : n < 3*w) : Tests n w := by
  haveI : NeZero n := ⟨by omega⟩
  refine ⟨inspect w,fun _ _ _ => depends u,fun r => ?_⟩
  rw [exact_check h k]
  constructor
  · exact fun p s => ⟨p.1 _,p.2 s⟩
  · intro p
    refine ⟨fun i => ?_,fun i => (p i).2⟩
    simpa only [Ring.ahead_back] using (p (back i)).1

theorem longer (p : Tests n w) {k : ℕ} (l : w ≤ k) : Tests n k := by
  obtain ⟨f,h,u⟩ := p
  refine ⟨f,fun s r t e => h s r t (fun i a => e i ?_),u⟩
  unfold covers at a ⊢
  omega

theorem sharp (h : 6 ≤ n) : Tests n w ↔ n/3+1 ≤ w := by
  constructor
  · intro k
    by_contra! p
    exact short (show 0 < n/3 by omega) (show 3*(n/3) ≤ n by omega) (longer k (by omega))
  · intro p
    exact enough (by omega) (by omega) (by omega)

end ClockNetwork.Overlap.Window
