import Formal.ClockTips

/-!
The entire zero-energy space. Both gates can be arbitrary, and the
input can be entangled. No assumed ordering, allowed-word projection
or chosen location of the origin is used in the energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {A D B : Type} [Fintype A] [Fintype D]
variable (l : Gate A) (r : Gate D) (f : Policy (graph n) B)

def trajectory (w : Spin A D) (z : Base n B) : Spin A D :=
  if ValidAt f z then evolve l r (reading z true) (reading z false) w else 0

theorem started (w : Spin A D) (t : ZMod n) :
    trajectory l r f w (start B t) = w := by
  have a : ValidAt f (start B t) := ⟨valid_blank ..,initial_tips _⟩
  rw [trajectory,if_pos a]
  simp only [reading,start,rest,ticks_self]; rfl

theorem follows {u v : Base n B} {m : Mask} (a : Link2 f u v m) (w : Spin A D) :
    trajectory l r f w v = pulse l r m (trajectory l r f w u) := by
  by_cases h : ValidAt f u
  · rw [trajectory,trajectory,if_pos h,if_pos ((invariant a).mp h),
      records a h true,records a h false,simultaneous]
  rw [trajectory,trajectory,if_neg h,if_neg (mt (invariant a).mpr h),pulse_zero]

variable [Fintype B]

def energy := form (penalty2 f) (Link2 f) (pulse l r)

theorem nonneg (v : Base n B → Spin A D) : 0 ≤ energy l r f v :=
  nonnegative _ _ _ (penalty2_nn f) v

theorem zero (v : Base n B → Spin A D) :
    energy l r f v = 0 ↔
      (∀ u, penalty2 f u ≠ 0 → v u = 0) ∧
      (∀ u z m, Link2 f u z m → v z = pulse l r m (v u)) :=
  conditions _ _ _ (penalty2_nn f) v

theorem selected (w : Spin A D) : energy l r f (trajectory l r f w) = 0 := by
  refine (zero ..).mpr ⟨fun u e => ?_,fun _ _ _ a => follows l r f a w⟩
  exact if_neg (mt paid e)

omit [Fintype B] in
theorem same_origin (v : Base n B → Spin A D)
    (step : ∀ u z m, Link2 f u z m → v z = pulse l r m (v u)) (t : ZMod n) :
    v (start B t) = v (start B 0) := by
  have next (i : ZMod n) : v (start B (i+1)) = v (start B i) := by
    have a : Link2 f (start B i) (start B (i+1)) quiet := by
      unfold start
      rw [← hop_rest i (i+1)]
      exact Link2.jump (f:=f) (p:=rest i) (t:=i) (x:=blank (graph n) B) rfl rfl
    exact step _ _ _ a
  apply (track n).joined (fun j => v (start B j) = v (start B 0)) ⟨0,rfl⟩ _ t
  intro i j d e
  rcases e with rfl|rfl
  · have k := next (i-1)
    rw [sub_add_cancel] at k
    exact k.symm.trans d
  exact (next i).trans d

theorem determined (v : Base n B → Spin A D) (h : energy l r f v = 0) :
    v = trajectory l r f (v (start B 0)) := by
  obtain ⟨pen,step⟩ := (zero ..).mp h
  let w := v (start B 0)
  have b (t : ZMod n) (x : Word (graph n) B) (p : Places n)
      (g : Grow f univ (blank (graph n) B) x) (a : Valid f t x) :
      v ((t,x),p) = trajectory l r f w ((t,x),p) := by
    induction g generalizing p with
    | start =>
      by_cases d : p = rest t
      · subst p
        change v (start B t) = trajectory l r f w (start B t)
        rw [started]
        exact same_origin l r f v step t
      rw [pen _ (vacant d),trajectory,if_neg (mt paid (vacant d))]
    | @add x k _ _ b ih =>
      have m : Move f k x (write f x k) := ⟨b,rfl⟩
      obtain ⟨q,e⟩ := take_left t (write f x k) k p
      subst p
      have s : Link2 f ((t,x),q) ((t,write f x k),take t (write f x k) k q)
          (fired t (write f x k) k q) := .turn ⟨m,a.count _ m.on⟩
      rw [step _ _ _ s, follows _ _ _ s, ih q (a.down m)]
  funext z
  by_cases a : Valid f z.1.1 z.1.2
  · exact b _ _ _ (a.built (track n)) a
  rw [pen _ (bad_word a),trajectory,if_neg (fun h => a h.1)]

theorem kernel (v : Base n B → Spin A D) :
    energy l r f v = 0 ↔ ∃! w, v = trajectory l r f w := by
  constructor
  · intro e
    refine ⟨v (start B 0),determined _ _ _ _ e,?_⟩
    rintro w eq; rw [eq,started]
  rintro ⟨w,eq,_⟩
  rw [eq]; exact selected ..

end ClockNetwork.Hands
