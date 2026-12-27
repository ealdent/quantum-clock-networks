import Formal.ClockOverlapCommutant

/-! The readout matrix may be an arbitrary coherent measurement of
the visible registers. It acts as the identity on both lamp banks
before restriction to the allowed rows. The *couplings* may touch
the local lamps. Measuring their values is unnecessary. -/
noncomputable section
namespace ClockNetwork.Overlap.Wire
open MatrixTest Resident Classical
variable {n : ℕ}
abbrev Seen (n : ℕ) := Report (Fin n) × Bool

def inside (K : Op (Seen n)) : Op (Word n) := fun x y =>
  if x.source = y.source ∧ x.relay = y.relay then K x.record y.record else 0

def visibleCell (x : Word n) (i : Fin n) :=
  (x.flags i,x.bit,x.left i,x.right i,x.record.1.mark i)

theorem measured (h : 2 ≤ n) (K : Op (Seen n))
    (k : ∀ i d, Commutes (inside K) (ask visibleCell i d)) :
    inside K = diag (fun x => K x.record x.record) := by
  have e := determined (inside K) visibleCell k (by
    intro x y t a
    have r : x.source = y.source ∧ x.relay = y.relay := by
      by_contra ne
      simp [inside,ne] at t
    apply same_body h
    intro i
    obtain ⟨u,b,p,q,m⟩ := (by simpa [visibleCell] using a i :
      x.flags i = y.flags i ∧ x.bit = y.bit ∧ x.left i = y.left i ∧
      x.right i = y.right i ∧ x.record.1.mark i = y.record.1.mark i)
    simp only [Word.cell,u,b,p,q,m,r.1,r.2])
  simpa [inside] using e

theorem resident (h : 2 ≤ n) (K : Op (Seen n)) :
    ((∀ i d, Commutes (inside K) (ask visibleCell i d)) ∧
     (∀ i, Commutes (inside K) (mix (One i)))) ↔
      ∃ d : Bool → ℂ, inside K = diag (fun x => d x.bit) := by
  constructor
  · rintro ⟨a,t⟩
    have eq := measured h K a
    rw [eq] at t ⊢
    obtain ⟨d,f⟩ := (visible_class h (fun w => K w w)).mp
      (fun i => (tests _ _).mp (t i))
    exact ⟨d,congrArg diag (funext f)⟩
  · rintro ⟨d,e⟩
    rw [e]
    refine ⟨reads _ _,fun i => (tests _ _).mpr ?_⟩
    exact fun x y k => congrArg d ((one_iff h _ _ _).mp k).1

theorem realizes_bit (h : 2 ≤ n) (d : Bool → ℂ) :
    inside (diag (fun w : Seen n => d w.2)) = diag (fun x => d x.bit) := by
  funext x y
  by_cases t : x = y
  · subst y; simp [inside,diag,Word.record]
  by_cases u : x.source = y.source ∧ x.relay = y.relay
  · have ne : x.record ≠ y.record := by
      intro p
      apply t
      apply same_body h
      intro i
      have e := congrArg (fun w : Seen n => (w.1.flag i,w.2,w.1.left i,w.1.right i,w.1.mark i)) p
      change (x.flags i,x.bit,x.left i,x.right i,x.record.1.mark i) =
        (y.flags i,y.bit,y.left i,y.right i,y.record.1.mark i) at e
      simp only [Prod.mk.injEq] at e
      simp only [Word.cell,u.1,u.2,e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2]
    simp [inside,u,ne,diag,t]
  · simp [inside,u,diag,t]

end ClockNetwork.Overlap.Wire
