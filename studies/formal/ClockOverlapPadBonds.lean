import Formal.ClockOverlapContactTest
import Formal.ClockOverlapWindowSpacing

/-! Two consecutive rungs suffice after constraining the left pad.
The test that a mismatch is next to a unique failed bond can be
replaced by the simpler ban on adjacent mismatches. -/
noncomputable section
namespace ClockNetwork.Overlap.Pad
open Resident Wire
open Pair (Row)
open Resident.Ring (Mask Good back ahead bad gate)
open RingPair (Admitted atCell)
variable {n : ℕ} [NeZero n] {r : Row n} {b : Bool}

def separated (r : Row n) := ∀ i, Window.mismatch r i → ¬Window.mismatch r (back i)

omit [NeZero n] in
/-- Two prefixes with the same initial symbol disagree on an interval.
If two different cells disagree then the next ordinary cell after
the lesser of them must disagree as well. -/
theorem interval (a : Fits r.1.flags b) (c : Fits r.2.flags b)
    (p : separated r) {i j : Fin n} (e : Window.mismatch r i) (d : Window.mismatch r j) (l : i < j) : False := by
  let k : Fin n := ⟨i.val+1,by omega⟩
  have g : back k = i := by ext; simp [k,back]
  have f : r.1.flags k = r.2.flags k := by
    by_contra t
    exact p k t (g.symm ▸ e)
  by_cases q : r.1.flags k = b
  · exact e ((earlier a i k (by simp [k,Fin.le_def]) q).trans
      (earlier c i k (by simp [k,Fin.le_def]) (f.symm.trans q)).symm)
  have lk : k ≤ j := by simp [k,Fin.le_def]; omega
  have u : r.1.flags j ≠ b := fun t => q (earlier a _ _ lk t)
  have v : r.2.flags j ≠ b := fun t => q (f.trans (earlier c _ _ lk t))
  have same : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y := by decide
  exact d (same _ _ _ u v)

def across (r : Row n) (i : Fin n) :=
  if r.1.flags i = r.2.flags i then r.1.cell i = r.2.cell i
  else r.1.left i = r.2.left i ∧ r.1.right i = r.2.right i

/-- Only the cells in columns back(i) and i occur in each conjunct. -/
def bond (r : Row n) (i : Fin n) :=
  across r i ∧ r.1.left (back i) = r.1.left i ∧
  (0 < i.val → r.1.flags i = r.1.left i → r.1.flags (back i) = r.1.left i) ∧
  (0 < i.val → r.2.flags i = r.1.left i → r.2.flags (back i) = r.1.left i) ∧
  (Window.mismatch r i → ¬Window.mismatch r (back i)) ∧
  (bad r.1.flags i = true → Pair.split i (back i) r)

theorem reduce (h : 2 ≤ n) : (∀ i, bond r i) ↔ Local r := by
  constructor
  · intro t
    have e : ∀ i, r.1.left i = r.1.left (ahead i) := fun i => by
      simpa only [Ring.back_ahead] using (t (ahead i)).2.1
    have q : Book.strain r.1.left = 0 := by
      simpa [Book.strain,Finset.card_eq_zero,Finset.filter_eq_empty_iff] using e
    have f (i : Fin n) := Book.same _ q i 0
    have a : Fits r.1.flags (r.1.left 0) :=
      fun i l => by simpa only [f i] using (t i).2.2.1 l
    have c : Fits r.2.flags (r.1.left 0) :=
      fun i l => by simpa only [f i] using (t i).2.2.2.1 l
    have p : separated r := fun i => (t i).2.2.2.2.1
    have one {i j : Fin n} (l : Window.mismatch r i) (d : Window.mismatch r j) : i = j := by
      rcases lt_trichotomy i j with s|s|s
      · exact (interval a c p l d s).elim
      · exact s
      · exact (interval a c p d l s).elim
    obtain ⟨k,u⟩ := Finset.card_eq_one.mp (show (Ring.faults r.1.flags).card = 1 from legal a)
    have z := (t k).2.2.2.2.2 ((Ring.fault _ _).mp (by simp [u]))
    intro i
    obtain ⟨v,_,w,y,_,g⟩ := t i
    refine ⟨⟨?_,g⟩,e i,w,y⟩
    unfold across at v
    split at v
    · next j => exact (if_pos j).mpr v
    · next j =>
      refine (if_neg j).mpr ⟨(Ring.gate_iff h u _).mpr ?_,v⟩
      by_cases l : r.1.flags k = r.2.flags k
      · exact Or.inr (one j (fun d => z (by simp [l,d])))
      · exact Or.inl (one j l)
  · intro t i
    obtain ⟨⟨v,z⟩,_,a,c⟩ := t i
    refine ⟨?_,by simpa only [Ring.ahead_back] using (t (back i)).2.1,a,c,?_,z⟩
    · unfold across
      split at v
      · next j => exact (if_pos j).mpr v
      · next j => exact (if_neg j).mpr v.2
    · exact fun e d => d (RingPair.unique h (Ne.symm (Ring.sep h i).1) (valid t) e)

end ClockNetwork.Overlap.Pad
