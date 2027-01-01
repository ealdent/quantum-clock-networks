import JetWardLocal

/-! # Uniform differential order of local expressions in their lapse inputs -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 205000
set_option maxHeartbeats 1110000

variable {ι : Type} [DecidableEq ι]

def Supported (S : Finset ι) (a : (ι → R) → L) : Prop :=
  ∀ i, i ∉ S → ∀ f t, a (Function.update f i t) = a f

def lower (i : ι) (t : R) (a : (ι → R) → L) (f : ι → R) :=
  a (Function.update f i (t*f i)) - region.constant t * a f

def Order (S : Finset ι) : ℕ → ((ι → R) → L) → Prop
  | 0, a => ∀ f, a f = 0
  | k+1, a => ∀ i ∈ S, ∀ t, Order S k (lower i t a)

variable {S T : Finset ι} {a b : (ι → R) → L} {i : ι} {k m : ℕ}

theorem Local.support (h : Local S a) : Supported S a := by
  intro i hi f t
  induction h with
  | zero | const => rfl
  | slot j =>
    dsimp only
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (by rw [e]; simp))]
  | add _ _ ih ik => dsimp only; rw [ih hi,ik hi]
  | neg _ ih => dsimp only; rw [ih hi]
  | mul _ _ _ ih ik =>
    dsimp only
    rw [ih (fun he => hi (Finset.mem_union_left _ he)),ik (fun he => hi (Finset.mem_union_right _ he))]
  | deriv _ _ ih => dsimp only; rw [ih hi]

theorem Supported.lower (h : Supported S a) (hi : i ∈ S) (t : R) :
    Supported S (JetWard.lower i t a) := by
  intro j hj f u
  have he : j ≠ i := fun e => hj (e ▸ hi)
  rw [JetWard.lower,JetWard.lower,Function.update_of_ne he.symm,
    Function.update_comm he,h j hj,h j hj]

namespace Order

theorem zero (S : Finset ι) (k : ℕ) : Order S k (fun _ => 0) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro i _ t
    have e : lower i t (fun _ => 0) = (fun _ => 0) := by funext f; unfold lower; ring
    rw [e]
    exact ih

theorem more (h : Order S k a) : Order S (k+1) a := by
  induction k generalizing a with
  | zero =>
    rw [show a = fun _ => 0 from funext h]
    exact zero _ _
  | succ k ih => exact fun i hi t => ih (h i hi t)

theorem mono (h : Order S k a) (le : k ≤ m) : Order S m a := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.more

theorem add (ha : Order S k a) (hb : Order S k b) :
    Order S k (fun f => a f + b f) := by
  induction k generalizing a b with
  | zero =>
    intro f
    change a f + b f = 0
    rw [show a f = 0 from ha f,show b f = 0 from hb f,add_zero]
  | succ k ih =>
    intro i hi t
    rw [show lower i t (fun f => a f + b f) =
      (fun f => lower i t a f + lower i t b f) by funext f; unfold lower; ring]
    exact ih (ha i hi t) (hb i hi t)

theorem times (h : Order S k a) (b : L) : Order S k (fun f => b * a f) := by
  induction k generalizing a with
  | zero =>
    intro f
    change b * a f = 0
    rw [show a f = 0 from h f,mul_zero]
  | succ k ih =>
    intro i hi t
    rw [show lower i t (fun f => b * a f) = (fun f => b * lower i t a f)
      by funext f; unfold lower; ring]
    exact ih (h i hi t)

theorem neg (ha : Order S k a) : Order S k (fun f => -a f) := by
  rw [show (fun f => -a f) = (fun f => (-1:L)*a f) by funext f; ring]
  exact ha.times _

theorem sub (ha : Order S k a) (hb : Order S k b) :
    Order S k (fun f => a f - b f) := by
  rw [show (fun f => a f - b f) = (fun f => a f + -b f) by funext f; ring]
  exact ha.add hb.neg

theorem mul (ha : Order S k a) (hb : Order T m b) (fa : Supported S a) (fb : Supported T b)
    (hd : Disjoint S T) : Order (S ∪ T) (k+m) (fun f => a f*b f) := by
  induction k generalizing m a b with
  | zero =>
    rw [show a = fun _ => 0 from funext ha]
    simp only [zero_mul]
    exact zero _ _
  | succ k ih =>
    induction m generalizing b with
    | zero =>
      rw [show b = fun _ => 0 from funext hb]
      simp only [mul_zero]
      exact zero _ _
    | succ m im =>
      intro i hi t
      rcases Finset.mem_union.mp hi with h | h
      · rw [show lower i t (fun f => a f*b f) = (fun f => lower i t a f*b f) by
           funext f
           rw [lower,lower,fb i (Finset.disjoint_left.mp hd h)]
           ring]
        exact (ih (ha i h t) hb (fa.lower h t) fb).mono (show k+(m+1) ≤ k+1+m by omega)
      · rw [show lower i t (fun f => a f*b f) = (fun f => a f*lower i t b f) by
           funext f
           rw [lower,lower,fa i (Finset.disjoint_left.mp hd.symm h)]
           ring]
        exact im (hb i h t) (fb.lower h t)

theorem deriv (h : Order S k a) (j : Fin 3) :
    Order S (k+1) (fun f => region.space.d j (a f)) := by
  induction k generalizing a with
  | zero =>
    rw [show a = fun _ => 0 from funext h]
    simp only [map_zero]
    exact zero _ _
  | succ k ih =>
    intro i hi t
    have e : lower i t (fun f => region.space.d j (a f)) =
        (fun f => region.space.d j (lower i t a f) + region.space.d j (region.constant t) * a f) := by
      funext f
      have g := congrArg (region.space.d j)
        (show lower i t a f + region.constant t * a f = a (Function.update f i (t*f i)) by
          rw [lower]; ring)
      rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at g
      rw [lower,← g]
      ring
    rw [e]
    exact (ih (h i hi t)).add (h.times _)

end Order

theorem Local.order (h : Local S a) : ∃ k, Order S k a := by
  induction h with
  | zero => exact ⟨0,Order.zero _ _⟩
  | const b => exact ⟨1,fun i hi => (Finset.notMem_empty i hi).elim⟩
  | slot j =>
    refine ⟨1,?_⟩
    intro i hi t f
    rw [Finset.mem_singleton.mp hi]
    change region.constant (Function.update f j (t*f j) j) -
      region.constant t * region.constant (f j) = 0
    rw [Function.update_self,map_mul]
    ring
  | add _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    exact ⟨max p q,(hp.mono (le_max_left _ _)).add (hq.mono (le_max_right _ _))⟩
  | neg _ ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨p,hp.neg⟩
  | mul ha hb hd ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    exact ⟨p+q,hp.mul hq ha.support hb.support hd⟩
  | deriv j _ ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨p+1,hp.deriv j⟩

#print axioms Local.support
#print axioms Order.mul
#print axioms Order.deriv
#print axioms Local.order
end ADM.Quantum.JetWard
