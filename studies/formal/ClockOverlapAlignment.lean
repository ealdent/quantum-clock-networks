import Formal.ClockOverlapParity

/-! Exact criterion for one choice throughout. Pinning any of the
anonymous alternatives leaves a square problem on the remaining
ports. The arbitrary pin is eliminated from the final test. -/
noncomputable section
namespace ClockNetwork.Overlap
open Finset
variable {V : Type} [Fintype V] {e : V ≃ V} (h : Single e) (s : V → Bool)
include h

/-- Any one omitted test makes every assignment of the other parities
possible. The proof uses a finite bijection, not evolution along e. -/
theorem cut (a : V) (b : Bool) :
    ∃ g : V → Bool, g a = b ∧ ∀ v, v ≠ a → g (e v) = (g v ^^ s v) := by
  classical
  let f (g : V → Bool) (v : V) := if v = a then g a else g v ^^ g (e v)
  have inj : Function.Injective f := by
    intro x y t
    have pin : x a = y a := by simpa [f] using congrFun t a
    let u (v : V) := x v ^^ y v
    have z : Fits e (fun _ => false) u := by
      apply close e _ _ a (by simp [loop])
      intro v ne
      have eq : (x v ^^ x (e v)) = (y v ^^ y (e v)) := by simpa [f,ne] using congrFun t v
      simp only [u,Bool.xor_false]
      have rearrange (p q r t : Bool) : (p ^^ q) = (r ^^ t) → (q ^^ t) = (p ^^ r) := by
        cases p <;> cases q <;> cases r <;> cases t <;> decide
      exact rearrange _ _ _ _ eq
    funext v
    have k := h u (by simpa [Fits] using z) v a
    simpa [u,pin] using k
  obtain ⟨g,k⟩ := Finite.injective_iff_surjective.mp inj (fun v => if v = a then b else s v)
  refine ⟨g,by simpa [f] using congrFun k a,?_⟩
  intro v ne
  have eq : (g v ^^ g (e v)) = s v := by simpa [f,ne] using congrFun k v
  rw [← eq]
  simp

omit [Fintype V] in
theorem one_name {g k : V → Bool} (hg : Fits e s g) (hk : Fits e s k)
    (a : V) (same : g a = k a) : g = k := by
  funext v
  have t := h (fun i => g i ^^ k i) (by
    intro j
    simp only [hg j,hk j]
    cases g j <;> cases k j <;> cases s j <;> rfl) v a
  simpa [same] using t

theorem aligned (a : V) (b : Bool) :
    loop s = 1 ↔ ∃! g : V → Bool, g a = b ∧ Fits e s g := by
  constructor
  · intro good
    obtain ⟨g,p,k⟩ := cut h s a b
    have ok := close e s g a good k
    exact ⟨g,⟨p,ok⟩,fun _ u => one_name h s u.2 ok a (u.1.trans p.symm)⟩
  · rintro ⟨_,⟨_,k⟩,_⟩
    exact forced k

theorem global [Nonempty V] :
    (∃ r, Section e s r) ↔ loop s = 1 := by
  constructor
  · rintro ⟨r,k⟩
    exact forced ((decode e s r).mp k).2
  · intro k
    obtain ⟨a⟩ := ‹Nonempty V›
    obtain ⟨g,⟨_,z⟩,_⟩ := (aligned h s a false).mp k
    exact ⟨_,(encode e s g).mpr z⟩

theorem complete [Nonempty V] (t : V → Bool) :
    loop s = loop t ↔ ∃ g, rename e s g = t := by
  constructor
  · intro k
    let u := fun v => s v ^^ t v
    have ok : loop u = 1 := by
      simp only [u,loop,sign_xor,prod_mul_distrib]
      change loop s * loop t = 1
      rw [k,loop_sq]
    obtain ⟨a⟩ := ‹Nonempty V›
    obtain ⟨g,⟨_,z⟩,_⟩ := (aligned h u a false).mp ok
    refine ⟨g,?_⟩
    funext v
    rw [rename,z v]
    simp only [u]
    cases g v <;> cases s v <;> cases t v <;> rfl
  · rintro ⟨g,rfl⟩
    exact (unchanged e s g).symm

end ClockNetwork.Overlap
