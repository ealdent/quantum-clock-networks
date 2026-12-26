import Formal.ClockOverlapAlignment

/-! Classify everything that can be carried unchanged by all compatible
matches. No assumption of a binary identity or a physical persisting
agent is needed. -/
noncomputable section
namespace ClockNetwork.Overlap
variable {V : Type} {X : Type*} {e : V ≃ V} {s : V → Bool}

def Agrees (e : V ≃ V) (s : V → Bool) (f : V × Bool → X) : Prop :=
  ∀ x, f (join e s x) = f x

theorem join_at (v : V) (b : Bool) :
    join e s (v,b) = (e v,b ^^ s v) := rfl

theorem strand {g : V → Bool} (k : Fits e s g) (x : V × Bool) :
    ((join e s x).2 ^^ g (join e s x).1) = (x.2 ^^ g x.1) := by
  obtain ⟨v,b⟩ := x
  rw [join_at]
  simp only [k v]
  cases b <;> cases s v <;> cases g v <;> rfl

variable (h : Single e)
include h

theorem all_names (f : V × Bool → X) {g : V → Bool} (hg : Fits e s g) (a : V) :
    Agrees e s f ↔ ∃ name : Bool → X, ∀ x, f x = name (x.2 ^^ g x.1) := by
  constructor
  · intro hf
    refine ⟨fun b => f (a,b ^^ g a),?_⟩
    rintro ⟨v,b⟩
    have k (c : Bool) : f (v,c ^^ g v) = f (a,c ^^ g a) := by
      refine h.constant (fun w => f (w,c ^^ g w)) ?_ v a
      intro w
      have z := hf (w,c ^^ g w)
      rw [join_at] at z
      simpa only [hg w,Bool.xor_assoc] using z
    simpa using k (b ^^ g v)
  · rintro ⟨d,t⟩ x
    rw [t,t x,strand hg]

variable [Fintype V]

theorem open_constant (a : V) (f : V → X) (t : ∀ v, v ≠ a → f (e v) = f v) (v : V) :
    f v = f a := by
  classical
  let g (w : V) := decide (f w = f a)
  have ok : Fits e (fun _ => false) g := by
    apply close e _ _ a (by simp [loop])
    intro w ne
    simp [g,t w ne]
  have r := h g (by simpa [Fits] using ok) v a
  simpa [g] using r

/-- A single mismatch identifies the two putative names. The two
points over every vertex must receive the *same* answer. -/
theorem no_names (odd : loop s = -1) (f : V × Bool → X) (hf : Agrees e s f)
    (x y : V × Bool) : f x = f y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨v,c⟩ := y
  obtain ⟨g,p,t⟩ := cut h s a false
  have walk (i : V) (z : Bool) : f (i,z ^^ g i) = f (a,z) := by
    have k (w : V) (ne : w ≠ a) :
        f (e w,z ^^ g (e w)) = f (w,z ^^ g w) := by
      rw [t w ne,← Bool.xor_assoc]
      exact hf (w,z ^^ g w)
    simpa [p] using open_constant h a (fun w => f (w,z ^^ g w)) k i
  have d : s a ≠ g (e a) := by
    intro eq
    rw [residual e s g a t,rename,p,eq] at odd
    simp at odd
    norm_num at odd
  have flip (z : Bool) : f (a,z) = f (a,!z) := by
    have m := hf (a,z)
    rw [join_at] at m
    have u : (z ^^ s a) = ((!z) ^^ g (e a)) := by
      cases z <;> cases k : s a <;> cases j : g (e a) <;> first | rfl | exact (d (k.trans j.symm)).elim
    rw [← m,u,walk]
  have finish : f (a,b) = f (a,c ^^ g v) := by
    generalize (c ^^ g v) = z
    cases b <;> cases z <;> first | rfl | exact flip _
  exact finish.trans (by simpa using (walk v (c ^^ g v)).symm)

theorem identity_test (s : V → Bool) (a : V) :
    (∃ f : V × Bool → Bool, Agrees e s f ∧ f (a,false) ≠ f (a,true)) ↔ loop s = 1 := by
  constructor
  · rintro ⟨f,k,d⟩
    exact (alternatives s).resolve_right fun z => d (no_names h z f k _ _)
  · intro ok
    obtain ⟨g,⟨p,k⟩,_⟩ := (aligned h s a false).mp ok
    exact ⟨fun x => x.2 ^^ g x.1, strand k, by simp [p]⟩

end ClockNetwork.Overlap
