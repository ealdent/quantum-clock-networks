import Formal.ClockOverlapSites

/-! Local decision of strict information gain between two physical
banks. This is a comparison within one configuration. The question
whether either bank was previously occupied is kept separate. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

open Resident
open Resident.Ring (Legal coords stripe turn)
open Resident.Ring.Panel (shift)
variable {n : ℕ} [NeZero n] {B K : Table (Legal n)}

open Resident.Ring (Mask Good back ahead)
open Pair (Row)
open RingPair (Admitted)

/-- At a seam endpoint, the neighbour away from the seam can
certify that only one flag is dark. -/
def access (a : Mask n) (i : Fin n) := a i = true ∨
  (i.val = 0 ∧ a (ahead i) = true) ∨ (i.val+1 = n ∧ a (back i) = true)

theorem local_knowledge (h : 2 ≤ n) {a : Mask n} (q : Good a)
    (w : World (Fin n)) (i : Fin n) : Wire.Knows a w i ↔ access a i := by
  rw [Wire.knows_iff,access]
  by_cases s : a i = true
  · simp [s]
  simp only [s,Bool.false_eq_true,false_or]
  obtain ⟨⟨b,k⟩,t⟩ := coords.surjective (⟨a,q⟩ : Legal n)
  have eq : stripe b k.val = a := congrArg Subtype.val t
  rw [← eq] at s ⊢
  constructor
  · intro p
    have u := p (ahead i) (Ring.sep h i).2
    have v := p (back i) (Ring.sep h i).1
    by_cases z : i.val = 0
    · exact Or.inl ⟨z,u⟩
    by_cases l : i.val+1 = n
    · exact Or.inr ⟨l,v⟩
    cases b <;> simp [stripe,back,ahead,z,l] at s u v <;> omega
  · intro p j e
    have d := (not_congr (Fin.ext_iff (a := j) (b := i))).mp e
    rcases p with ⟨z,t⟩|⟨l,t⟩
    · have u : i.val+1 ≠ n := by omega
      cases b <;> simp [stripe,ahead,u] at s t ⊢ <;> omega
    · have u : i.val ≠ 0 := by omega
      cases b <;> simp [stripe,back,u] at s t ⊢ <;> omega

omit [NeZero n] in
theorem refinement {a b : Mask n} (s : sub a b) (w v : World (Fin n))
    (e : Wire.view b v = Wire.view b w) : Wire.view a v = Wire.view a w := by
  rw [Pair.equal] at e ⊢
  exact ⟨e.1,e.2.1,e.2.2.1,fun i z => e.2.2.2 i (s i z)⟩

omit [NeZero n] in
theorem nested (h : 2 ≤ n) {r : Row n} (a : Admitted r) :
    sub r.2.flags r.1.flags ∨ sub r.1.flags r.2.flags := by
  by_cases u : sub r.2.flags r.1.flags
  · exact Or.inl u
  rw [sub] at u
  push_neg at u
  obtain ⟨i,b,t⟩ := u
  refine Or.inr (fun j lit => ?_)
  by_cases k : i = j
  · exact k ▸ b
  exact (RingPair.unique h k a (fun e => t (e.trans b))).symm.trans lit

theorem local_gain (h : 2 ≤ n) {r : Row n} (a : Admitted r)
    (w : World (Fin n)) (i : Fin n) :
    Wire.Gain r.2.flags r.1.flags w i ↔ access r.1.flags i ∧ ¬access r.2.flags i := by
  rw [← local_knowledge h a.1 w,← local_knowledge h (a := r.2.flags) (RingPair.other h a).1.1 w]
  constructor
  · exact fun t => ⟨t.2.2,t.2.1⟩
  rintro ⟨l,d⟩
  rcases nested h a with s|s
  · exact ⟨refinement s w,d,l⟩
  · exact (d (fun v e => l v (refinement s w v e))).elim

theorem inside (h : 2 ≤ n) {r : Row n} (a : Admitted r)
    (w : World (Fin n)) {i : Fin n} (l : 0 < i.val) (u : i.val+1 < n) :
    Wire.Gain r.2.flags r.1.flags w i ↔ r.1.flags i = true ∧ r.2.flags i = false := by
  rw [local_gain h a]
  simp [access,ne_of_gt l,ne_of_lt u]

end ClockNetwork.Overlap.Network
