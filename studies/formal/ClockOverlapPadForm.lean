import Formal.ClockOverlapPadResult

/-! Classify every compact row, including the ends of the run.
Both banks start with the pad symbol, possibly zero times. Their
two run lengths are consecutive. Neither bank has temporal priority. -/
noncomputable section
namespace ClockNetwork.Overlap.Pad
open Resident Wire
open Pair (Row)
open Resident.Ring (Mask stripe turn)
variable {n : ℕ} [NeZero n] {r : Row n} {b : Bool}

def cut (x : Word n) (b : Bool) (m : ℕ) : Word n :=
  {x with flags := stripe b m, left := Book.blank b}

def line (x : Word n) (b : Bool) (m : ℕ) : Row n :=
  (cut x b m,cut x b (m+1))

omit [NeZero n] in
theorem step (x : Word n) (b : Bool) (i : Fin n) :
    cut x b (i.val+1) = compareCell (i,none) (cut x b i.val) := by
  simp [cut,compareCell,Ring.flip_stripe b i]

theorem fits_line (h : 2 ≤ n) {x : Word n} (d : direct x) (b : Bool) {m : ℕ} (u : m < n) :
    Compact (line x b m) := by
  let i : Fin n := ⟨m,u⟩
  refine ⟨checked.mpr ⟨?_,b,rfl,stripe_fits b _,stripe_fits b _⟩,d,d⟩
  have t : turn (stripe b i.val) = (stripe b (i.val+1) : Mask n) :=
    (Ring.on_fault h _ i (Ring.sole b i)).1.trans (Ring.stride h b i)
  rw [line,RingPair.possibilities h]
  refine ⟨legal (stripe_fits b _),Or.inl ?_⟩
  change cut x b (i.val+1) = lift turn (cut x b i.val)
  simp [cut,lift,t]

omit [NeZero n] in
theorem at_switch (h : 2 ≤ n) {i : Fin n} (t : RingPair.Admitted r)
    (e : r.1.flags i ≠ r.2.flags i) (a : Fits r.1.flags b)
    (c : Fits r.2.flags b) (l : r.1.left = Book.blank b) (k : r.1.flags i ≠ b) :
    r = line r.1 b i.val := by
  have f : r.2.flags i = b := by
    have aux : ∀ x y z : Bool, x ≠ y → x ≠ z → y = z := by decide
    exact aux _ _ _ e k
  have w : r.1.flags = stripe b i.val := by
    funext j
    rw [stripe]
    split
    · next u => exact (RingPair.unique h (by omega) t e).trans (earlier c _ _ (le_of_lt u) f)
    · next u =>
      have d : r.1.flags j ≠ b := fun q => k (earlier a _ _ (le_of_not_gt u) q)
      exact (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ d
  have g : cut r.1 b i.val = r.1 := by simp [cut,← w,← l]
  rw [line,step,g,← RingPair.partner h t e]

theorem form (h : 2 ≤ n) (t : Compact r) :
    ∃ (x : Word n) (b : Bool) (i : Fin n), direct x ∧
      (r = line x b i.val ∨ r.swap = line x b i.val) := by
  obtain ⟨p,b,l,a,c⟩ := checked.mp t.1
  obtain ⟨k,u⟩ := Finset.card_eq_one.mp (show (Ring.faults r.1.flags).card = 1 from p.1)
  obtain ⟨i,e,_⟩ := Window.assigns p.2 ((Ring.fault _ k).mp (by simp [u]))
  change r.1.flags i ≠ r.2.flags i at e
  by_cases d : r.1.flags i = b
  · have q := (RingPair.other h p).1
    have f : r.2.left = Book.blank b :=
      (congrArg World.left (RingPair.other h p).2).symm.trans l
    exact ⟨r.2,b,i,t.2.2,Or.inr (at_switch h q e.symm c a f (fun z => e (d.trans z.symm)))⟩
  · exact ⟨r.1,b,i,t.2.1,Or.inl (at_switch h p e a c l d)⟩

end ClockNetwork.Overlap.Pad
