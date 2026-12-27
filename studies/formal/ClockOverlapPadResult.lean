import Formal.ClockOverlapPadPartners

/-! Full witness in the original registers. The candidates are picked
out just by the local rule and the two physical differences. No wave,
law of motion, sampling distribution, or persistent subject appears. -/
noncomputable section
namespace ClockNetwork.Overlap.Pad
open Resident Wire
open Pair (Row)
open RingPair (touch both)
open Resident.Ring (Mask turn)
variable {n : ℕ} [NeZero n]

def unionMask (z : Board n) : Mask n := fun i => z.1.1 i || z.2.1 i

def acquired (w z : Board n) (i : Fin n) :=
  Gain (unionMask w) (unionMask z) (Ring.world z.1.2.1) i

omit [NeZero n] in
theorem joint (s r : Row n) (i : Fin n) :
    Pair.LearnedBoth s r r.1.data i ↔ acquired (board s) (board r) i :=
  Pair.joint_iff s r r.1.data i

theorem neighbours (x : Word n) (m : ℕ) (u : m+3 < n) (w : Board n) :
    accepts w ∧ apart (board (display x (m+1))) w ↔
      w = board (display x m) ∨ w = board (display x (m+2)) := by
  have h : 2 ≤ n := by omega
  have p := displayed h x (m+1) (by omega)
  have l := displayed h x m (by omega)
  have k := displayed h x (m+2) u
  let y := {x with right := Book.blank x.bit,left := Book.blank true}
  obtain ⟨_,a,b⟩ := RingPair.tables y m (by omega)
  change both turn.symm (display x (m+1)) = display x m at a
  change both turn (display x (m+1)) = display x (m+2) at b
  constructor
  · rintro ⟨e,t⟩
    obtain ⟨s,q,rfl⟩ := (support h w).mp e
    rcases force h p q t with d|d
    · exact Or.inr (congrArg board (d.trans b))
    · exact Or.inl (congrArg board (d.trans a))
  · rintro (rfl|rfl)
    · exact ⟨(support h _).mpr ⟨_,l,rfl⟩,
        (derive h p l).mpr ((RingPair.exactly h (valid p.1)).mpr (Or.inr a.symm)).2⟩
    · exact ⟨(support h _).mpr ⟨_,k,rfl⟩,
        (derive h p k).mpr ((RingPair.exactly h (valid p.1)).mpr (Or.inl b.symm)).2⟩

theorem result (lamps : Mask n) (m : ℕ) (u : m+3 < n) :
    let i : Fin n := ⟨m+1,by omega⟩
    ∃ z l k : Board n, accepts z ∧ z.1.2.1.1.1 = lamps ∧
      z.1.1 = Ring.stripe true (m+2) ∧ z.2.1 = Ring.stripe true (m+1) ∧
      Gain z.2.1 z.1.1 (Ring.world z.1.2.1) i ∧
      (∀ w, accepts w ∧ apart z w ↔ w = l ∨ w = k) ∧
      acquired l z i ∧ ¬acquired k z i ∧ ¬acquired z z i ∧
      ¬∃ test : Board n → Prop, ∀ w, accepts w → apart z w → (test z ↔ acquired w z i) := by
  have h : 2 ≤ n := by omega
  obtain ⟨x,_,_,v,_⟩ := any_source (Book.blank false) lamps 0 false
  obtain ⟨_,_,_,_,_,g,a,b,c⟩ := three {x with right := Book.blank x.bit} m u
  let z := board (display x (m+1))
  let l := board (display x m)
  let k := board (display x (m+2))
  let i : Fin n := ⟨m+1,by omega⟩
  have yes : acquired l z i := (joint (display x m) (display x (m+1)) i).mp a
  have no : ¬acquired k z i := (joint (display x (m+2)) (display x (m+1)) i).not.mp b
  have stay : ¬acquired z z i := (joint (display x (m+1)) (display x (m+1)) i).not.mp c
  have t := neighbours x m u
  refine ⟨z,l,k,(support h _).mpr ⟨_,displayed h x (m+1) (by omega),rfl⟩,
    v,rfl,rfl,g,t,yes,no,stay,?_⟩
  obtain ⟨a₁,a₂⟩ := (t l).mpr (Or.inl rfl)
  obtain ⟨b₁,b₂⟩ := (t k).mpr (Or.inr rfl)
  rintro ⟨test,p⟩
  exact no ((p _ b₁ b₂).mp ((p _ a₁ a₂).mpr yes))

end ClockNetwork.Overlap.Pad
