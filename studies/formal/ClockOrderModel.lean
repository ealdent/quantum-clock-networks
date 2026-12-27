import Formal.ClockOrderLink

/-!
A converse for this family, including the cells not scored by the inequality.
d is the chosen order, k is a second fair bit shared with Bob. Charlie gets
both settings from the labs. There is no message to or from Bob.
-/
noncomputable section
namespace ClockNetwork.OrderModel
open OrderEcho OrderBound OrderLink

/-- Conditional on d and k, Charlie returns d with weight r, k xor z
with weight t, and a fair coin with remaining weight 1-r-t. -/
def response (r t : ℝ) (d k z c : Bool) : ℝ :=
  (if c=d then r else 0) + (if c = (k ^^ z) then t else 0) + (1-r-t)/2

theorem coin_law {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (h : r+t ≤ 1) (d k z : Bool) :
    (∀ c, 0 ≤ response r t d k z c) ∧ response r t d k z false + response r t d k z true = 1 := by
  constructor
  · intro c
    unfold response
    split_ifs <;> linarith
  · cases d <;> cases k <;> cases z <;> simp [response] <;> ring

def sector (d : Bool) (r t : ℝ) : Box := fun y z b c =>
  if y then (1 + sign c * (sign d * r + sign b * sign z * t))/4
  else if b=d then (1 + sign c * sign d * r)/2 else 0

/-- Average over k. Bob returns k at X and d at Z. -/
theorem shared_coin (d : Bool) (r t : ℝ) (y z b c : Bool) :
    sector d r t y z b c =
      ((if b = (if y then false else d) then response r t d false z c else 0) +
       (if b = (if y then true else d) then response r t d true z c else 0))/2 := by
  cases d <;> cases y <;> cases z <;> cases b <;> cases c <;>
    norm_num [sector, sign, response] <;> ring

theorem ns {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (h : r+t ≤ 1) (d : Bool) :
    NoSignal (sector d r t) := by
  constructor
  · intro y z b c
    rw [shared_coin]
    have h₀ := (coin_law hr ht h d false z).1 c
    have h₁ := (coin_law hr ht h d true z).1 c
    split_ifs <;> linarith
  · intro y z
    cases d <;> cases y <;> norm_num [sector, sign] <;> ring
  · intro y b
    cases y <;> cases b <;> norm_num [bob, sector, sign] <;> ring
  · intro z c
    cases d <;> cases c <;> cases z <;> norm_num [sector, sign] <;> ring

/-- For nonzero lab inputs Charlie replaces the k xor z answer by a fair bit.
The earlier lab outputs zero, the later one the earlier lab's input. -/
def simulator (r t : ℝ) : Law := fun x₁ x₂ y z b c f =>
  let u := if x₁ = false ∧ x₂ = false then t else 0
  ((if f (false,x₁) then sector false r u y z b c else 0) +
   (if f (x₂,false) then sector true r u y z b c else 0))/2

/-- Equality for EVERY pair of lab reports, both other outputs and all settings.
When the weights are invalid this is only an algebraic identity. -/
theorem reproduce (v r s : ℝ) :
    probability v r s = simulator r (v*s) := by
  funext x₁ x₂ y z b c f
  have s₀ : sign false = 1 := rfl
  have s₁ : sign true = -1 := rfl
  simp only [probability, simulator, (messages x₁ x₂).1, (messages x₁ x₂).2, Prod.mk.injEq,
    true_and]
  by_cases e : x₁ = false ∧ x₂ = false
  · obtain ⟨rfl,rfl⟩ := e
    cases hf : f (false,false) <;> cases y <;> cases b <;>
      norm_num [sector, effect, s₀, s₁, hf] <;> ring
  · have h : ¬ (x₂ = false ∧ x₁ = false) := fun a => e a.symm
    cases y <;> cases b <;> simp [e, h, sector, effect, s₀, s₁] <;> split_ifs <;> ring

def branch (d : Bool) (r t : ℝ) : Game where
  g := (relay d).g
  h := sector d r t

theorem causal {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (h : r+t ≤ 1) (d : Bool) :
    Valid (branch d r t) ∧ NoFuture (branch d r t) (!d) := by
  obtain ⟨good,earlier,_⟩ := relay_valid d
  refine ⟨⟨ns hr ht h d,good.nonneg,?_⟩,earlier⟩
  intro b x u
  change (relay d).g b x u false + (relay d).g b x u true = bob (sector d r t) false b
  rw [good.shared]
  cases b <;> cases d <;> norm_num [bob, sector, relay, sign] <;> ring

theorem split_game (v r s : ℝ) :
    game v r s = gameMix (1/2) (branch false r (v*s)) (branch true r (v*s)) := by
  have hg : (game v r s).g = (gameMix (1/2) (branch false r (v*s)) (branch true r (v*s))).g := by
    funext b x u a
    rw [g_law]
    cases b <;> by_cases e : a = x <;> norm_num [gameMix, branch, mix, relay, e]
  have hh : (game v r s).h = (gameMix (1/2) (branch false r (v*s)) (branch true r (v*s))).h := by
    funext y z b c
    rw [h_law]
    cases y <;> cases b <;> cases z <;> cases c <;> norm_num [gameMix, branch, sector, boxMix, mix, sign] <;> ring
  exact congrArg₂ Game.mk hg hh

/-- Exact boundary for the scored marginals. The simulator above also
supplies the complete data below the boundary, with the same shared coins. -/
theorem threshold {v r s : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ v*s) :
    DefiniteOrder (game v r s) ↔ r + v*s ≤ 1 := by
  constructor
  · intro h
    exact le_of_not_gt fun e => no_order e h
  · intro h
    obtain ⟨p,e⟩ := causal hr ht h false
    obtain ⟨q,f⟩ := causal hr ht h true
    exact ⟨1/2,_,_,by norm_num,by norm_num,p,e,q,f,split_game v r s⟩

end ClockNetwork.OrderModel
