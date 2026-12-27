import Formal.ClockOverlapPadSlots

/-! An exact count on the original bits. All lamps, both spatial
alignments and both values of the selected hidden relay occur. -/
noncomputable section
namespace ClockNetwork.Overlap.Pad
open Resident Wire
open Pair (Row)
open RingPair (Admitted anchor side)
open Resident.Ring (Mask Legal turn)
variable {n : ℕ} [NeZero n]

def label (i : Fin n) (r : {r : Row n // Compact r}) : Legal n × Bool × Mask n × Bool :=
  (⟨r.val.1.flags,(valid r.property.1).1⟩,side r.val,r.val.1.source,r.val.1.relay i)

theorem one (h : 2 ≤ n) (i : Fin n) : Function.Injective (label i) := by
  intro r s e
  simp only [label,Prod.mk.injEq,Subtype.mk.injEq] at e
  exact Subtype.ext (determine h r.property s.property e.1 e.2.1 e.2.2.1 e.2.2.2)

theorem all (h : 2 ≤ n) (i : Fin n) : Function.Surjective (label i) := by
  rintro ⟨a,d,q,k⟩
  obtain ⟨x,p,e,l,u⟩ := any_source a.val q i k
  obtain ⟨v,t,_⟩ := unique_pad h (RingPair.anchor_ok h x a.property d)
  let y := {x with left := v}
  have eq : setLeft (anchor x a.val d) v = anchor y a.val d := by cases d <;> rfl
  rw [eq] at t
  have b : direct (anchor y a.val d).2 := by cases d <;> exact p
  refine ⟨⟨_,t,p,b⟩,Prod.ext rfl (Prod.ext (direction h y a d) (Prod.ext l ?_))⟩
  change hide a.val x.bit x.field i = k
  rw [← e]
  exact u

def layouts (h : 2 ≤ n) (i : Fin n) :
    {z : Board n // accepts z} ≃ Legal n × Bool × Mask n × Bool := by
  let f : {r : Row n // Compact r} → {z : Board n // accepts z} := fun r =>
    ⟨board r.val,(support h _).mpr ⟨r.val,r.property,rfl⟩⟩
  have e : Function.Bijective f := by
    constructor
    · exact fun r s k => Subtype.ext (unique_board r.property s.property (congrArg Subtype.val k))
    · intro z
      obtain ⟨r,t,q⟩ := (support h _).mp z.property
      exact ⟨⟨r,t⟩,Subtype.ext q⟩
  exact (Equiv.ofBijective f e).symm.trans (Equiv.ofBijective _ ⟨one h i,all h i⟩)

theorem count (h : 2 ≤ n) : Nat.card {z : Board n // accepts z} = 4*n*2^n*2 := by
  rw [Nat.card_congr (layouts h 0),Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod,Ring.count,Fintype.card_bool,Mask,StillGround.Cube,
    Fintype.card_fun,Fintype.card_fin]
  ring

theorem census : Nat.card {z : Board 6 // accepts z} = 3072 := by
  rw [count (by decide)]
  decide

end ClockNetwork.Overlap.Pad
