import Formal.ClockToken

/-!
A particle and the local receipt tests preclude cycles on a track.
A cycle would use both neighbours of every one of its vertices. It
would therefore fill the whole graph and include the particle itself.
This also proves connectivity of the zero-penalty configurations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Token

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

variable [Fintype V] {f : Policy G B} {x : Word G B} {t : V}

theorem Valid.noLoop (v : Valid f t x) (track : Track G) : NoLoop x := by
  intro S _ k
  by_contra n
  push_neg at n
  have next (i : S) : ∃ j : S, sees x j.val i.val := by
    obtain ⟨j,hj,h⟩ := n i i.property
    exact ⟨⟨j,hj⟩,h⟩
  choose c cites using next
  have inj : Function.Injective c := by
    intro i j h
    apply Subtype.ext
    exact v.single (cites i) (by rw [h]; exact cites j)
  have all := Finite.surjective_of_injective inj
  have prev (i : V) (hi : i ∈ S) : ∃ j ∈ S, sees x i j := by
    obtain ⟨j,e⟩ := all ⟨i,hi⟩
    exact ⟨j,j.property,by simpa only [e] using cites j⟩
  have close : ∀ i j, i ∈ S → G.Adj i j → j ∈ S := by
    intro i j hi e
    obtain ⟨a,ha,u⟩ := prev i hi
    obtain ⟨b,hb,w⟩ := n i hi
    have edge := sees_adj u
    have other := sees_adj (show sees x b i from w)
    have diff : a ≠ b := by
      rintro rfl
      exact (v.honest.pair i a edge (sees_active u) (v.honest.cites u)).mp u w
    rcases track.narrow i a b edge other.symm diff j e with eq|eq
    · rw [eq]; exact ha
    rw [eq]; exact hb
  obtain ⟨j,_,p⟩ := prev t (track.joined (· ∈ S) k close t)
  exact p (v.empty j)

theorem Valid.built (v : Valid f t x) (track : Track G) : Grow f univ (blank G B) x :=
  (v.noLoop track).build v.honest

/-- A dormant particle is possible in a valid word only if the other
registers are blank too. -/
theorem Valid.unbound (v : Valid f t x) (track : Track G) (off : x t = none) :
    x = blank G B := by
  have p := v.built track
  suffices ∀ y, Grow f univ (blank G B) y → Valid f t y → y t = none → y = blank G B from
    this x p v off
  intro y l
  induction l with
  | start => exact fun _ _ => rfl
  | @add z j _ _ b ih =>
    intro a h
    have e : j ≠ t := by rintro rfl; exact written f z _ h
    have m : Move f j z (write f z j) := ⟨b,rfl⟩
    have zb := ih (a.down m) (by rwa [← m.elsewhere e.symm])
    obtain ⟨k,r,_⟩ := a.parent e m.on
    exact (((sees_write f z _ _).mp r).2 (by rw [zb]; rfl)).elim

/-- A conserved scalar on links is constant on the entire valid sector. -/
theorem connected {α : Type} (track : Track G) {u : State G B → α}
    (h : ∀ a b, Link f a b → u a = u b) (v : Valid f t x) (j : V) :
    u (t,x) = u (j,blank G B) := by
  have light : ∀ y, Grow f univ (blank G B) y → Valid f t y →
      u (t,y) = u (t,blank G B) := by
    intro y p
    induction p with
    | start => exact fun _ => rfl
    | @add z i _ _ b ih =>
      intro a
      have m : Move f i z (write f z i) := ⟨b,rfl⟩
      have e : Link f (t,z) (t,write f z i) :=
        Or.inl ⟨rfl,i,Or.inl ⟨m,a.count _ m.on⟩⟩
      exact (h _ _ e).symm.trans (ih (a.down m))
  refine (light x (v.built track) v).trans ?_
  apply track.joined (fun k => u (t,blank G B) = u (k,blank G B)) ⟨t,rfl⟩ _ j
  intro k l e edge
  exact e.trans (h _ _ (Or.inr ⟨rfl,edge,rfl,rfl⟩))

end ClockNetwork.Token
