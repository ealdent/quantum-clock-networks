import Formal.ClockOverlapPadCount

/-! All alternatives used by the knowledge test are still physical
after both pads have been constrained. Explicit opposite neighbours
are available without an energy, probability, or time assumption. -/
noncomputable section
namespace ClockNetwork.Overlap.Pad
open Resident Wire
open Pair (Row LearnedBoth)
open RingPair (touch)
open Resident.Ring (Mask)
variable {n : ℕ} [NeZero n] {r : Row n}

theorem parity {x : Word n} : direct x ↔ x.data.right = Book.blank (obstructed x.data.source) := by
  change direct x ↔ x.right = Book.blank (obstructed x.source)
  rw [direct,output]

theorem possible (h : 2 ≤ n) (t : Compact r) (a : Mask n) (v : World (Fin n))
    (q : view a v = view a r.1.data) :
    ∃ s, Compact s ∧ s.1.flags = r.1.flags ∧ s.2.flags = r.2.flags ∧
      s.1.data = v ∧ s.2.data = v := by
  obtain ⟨l,e,w,_⟩ := Pair.equal.mp q
  obtain ⟨s,k,b,c,u,y⟩ := realize h t.1 v l
  have d : v.right = Book.blank (obstructed v.source) := by
    rw [e,w]
    exact parity.mp t.2.1
  exact ⟨s,⟨k,parity.mpr (u.symm ▸ d),parity.mpr (y.symm ▸ d)⟩,b,c,u,y⟩

/-- Either bank may be used alone. The union mask gives the test on both. -/
theorem hidden (h : 2 ≤ n) (t : Compact r) (a : Mask n) (i : Fin n) :
    ¬Knows a r.1.data i ↔ ∃ s, Compact s ∧ s.1.flags = r.1.flags ∧ s.2.flags = r.2.flags ∧
      see a s.1.data = see a r.1.data ∧ s.1.source i ≠ r.1.source i := by
  constructor
  · intro e
    unfold Knows at e
    push_neg at e
    obtain ⟨v,l,k⟩ := e
    obtain ⟨s,w,b,c,u,_⟩ := possible h t a v l
    exact ⟨s,w,b,c,by rw [u]; exact congrArg Prod.fst l,(congrArg (fun z => z.source i) u).trans_ne k⟩
  · rintro ⟨s,w,_,_,l,k⟩ e
    have p : s.1.data.right = r.1.data.right := congrArg Report.right l
    rw [parity.mp w.2.1,parity.mp t.2.1] at p
    exact k (e _ (Prod.ext l (congrFun p i)))

def display (x : Word n) (m : ℕ) := exampleWord {x with right := Book.blank x.bit} m

theorem displayed (h : 2 ≤ n) (x : Word n) (m : ℕ) (u : m+1 < n) : Compact (display x m) :=
  ⟨allowed h _ _ u,rfl,rfl⟩

theorem comparison (h : 2 ≤ n) {z : Board n} (t : accepts z)
    {i : Fin n} (l : 0 < i.val) (u : i.val+1 < n) :
    Gain z.2.1 z.1.1 (Ring.world z.1.2.1) i ↔ z.1.1 i = true ∧ z.2.1 i = false := by
  obtain ⟨r,k,rfl⟩ := (support h z).mp t
  exact interior h k.1 l u

/-- Counterexample for arbitrary lamps and either choice of hidden
relay. A decision on the full board cannot agree with the two
conditional gain verdicts. -/
theorem no_history (x : Word n) (m : ℕ) (u : m+3 < n) :
    let r := display x (m+1)
    let i : Fin n := ⟨m+1,by omega⟩
    accepts (board r) ∧ Gain r.2.flags r.1.flags r.1.data i ∧
    ¬∃ test : Board n → Prop, ∀ s, Compact s → touch r s →
      (test (board r) ↔ LearnedBoth s r r.1.data i) := by
  have h : 2 ≤ n := by omega
  obtain ⟨_,_,_,a,b,g,l,k,_⟩ := three {x with right := Book.blank x.bit} m u
  dsimp only
  refine ⟨(support h _).mpr ⟨_,displayed h x (m+1) (by omega),rfl⟩,g,?_⟩
  rintro ⟨test,v⟩
  exact k ((v _ (displayed h x (m+2) u) b).mp
    ((v _ (displayed h x m (by omega)) a).mpr l))

end ClockNetwork.Overlap.Pad
