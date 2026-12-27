import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The order inequality of van der Lugt, Barrett and Chiribella (2023), Theorem 1,
https://doi.org/10.1038/s41467-023-40162-8. We work with the two marginals
needed for the test. A binary flag indexes either causal orders or, separately,
a held-out record. Each decomposition needs its own independence assumptions.
-/

noncomputable section
namespace ClockNetwork.OrderBound

/-- p y z b c at x₁ = x₂ = 0. False encodes 0. -/
abbrev Box := Bool → Bool → Bool → Bool → ℝ

def bob (p : Box) (y b : Bool) : ℝ := p y false b false + p y false b true

/-- Within this box Bob cannot signal to Charlie or vice versa. -/
structure NoSignal (p : Box) : Prop where
  nonneg : ∀ y z b c, 0 ≤ p y z b c
  total : ∀ y z, p y z false false + p y z false true +
    p y z true false + p y z true true = 1
  left : ∀ y b, p y true b false + p y true b true = bob p y b
  right : ∀ z c, p true z false c + p true z true c = p false z false c + p false z true c

/-- Uniform settings. Win if b xor c = y z. -/
def chsh (p : Box) : ℝ :=
  (p false false false false + p false false true true +
   p false true false false + p false true true true +
   p true false false false + p true false true true +
   p true true false true + p true true true false) / 4

/-- An exact certificate for the bound using either choice of Bob's less likely bit.
The four terms on the left are probabilities of specific losses. -/
theorem chsh_identity {p : Box} (h : NoSignal p) (b : Bool) :
    chsh p + (p false false b (!b) + p false true b (!b) +
      p true false (!b) b + p true true b b) / 2 = 3/4 + bob p false b / 2 := by
  have hb := h.left false b
  have hb' := h.left true b
  unfold bob at hb hb'
  unfold chsh bob
  cases b <;> simp only [Bool.not_false, Bool.not_true] at * <;>
    linarith only [hb, hb', h.right false false, h.right true false, h.total false false,
      h.total false true, h.total true false, h.total true true]

theorem chsh_bound {p : Box} (h : NoSignal p) :
    chsh p ≤ 3/4 + min (bob p false false) (bob p false true) / 2 := by
  have bound (b : Bool) : chsh p ≤ 3/4 + bob p false b / 2 := by
    rw [← chsh_identity h b]
    exact le_add_of_nonneg_right (div_nonneg
      (add_nonneg (add_nonneg (add_nonneg (h.nonneg ..) (h.nonneg ..)) (h.nonneg ..))
        (h.nonneg ..)) (by norm_num))
  rcases le_total (bob p false false) (bob p false true) with hl | hr
  · rw [min_eq_left hl]
    exact bound false
  · rw [min_eq_right hr]
    exact bound true

def mix (t s₀ s₁ : ℝ) : ℝ := t * s₀ + (1 - t) * s₁

def boxMix (t : ℝ) (p q : Box) : Box := fun y z b c => mix t (p y z b c) (q y z b c)

theorem chsh_mix (t : ℝ) (p q : Box) :
    chsh (boxMix t p q) = mix t (chsh p) (chsh q) := by
  unfold chsh boxMix mix
  ring

theorem mix_mono {t u v x y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : u ≤ x) (hv : v ≤ y) :
    mix t u v ≤ mix t x y :=
  add_le_add (mul_le_mul_of_nonneg_left hu ht) (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht'))

/-- Suppose a surviving classical bit w has probability t of being 0 independently
of y,z and the boxes conditional on w are non-signalling. The weighted error in
predicting b by w at y = 0 limits the Bell score. No order assumption is used. -/
theorem archive_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {p q : Box} (hp : NoSignal p) (hq : NoSignal q) :
    chsh (boxMix t p q) ≤ 3/4 + mix t (bob p false true) (bob q false false) / 2 := by
  rw [chsh_mix]
  have hl := (chsh_bound hp).trans
    (show _ ≤ 3/4 + bob p false true / 2 by linarith [min_le_right (bob p false false) (bob p false true)])
  have hr := (chsh_bound hq).trans
    (show _ ≤ 3/4 + bob q false false / 2 by linarith [min_le_left (bob q false false) (bob q false true)])
  apply (mix_mono ht ht' hl hr).trans
  unfold mix
  exact le_of_eq (by ring)

/-- In g b x u a we fix y = 0 and average over z. For b = 0 the event
is (B = 0, A₂ = a) at (x₁,x₂) = (x,u). For b = 1 the event is
(B = 1, A₁ = a) at (x₁,x₂) = (u,x). Thus x is always the bit to guess.
These are joint probabilities, without conditioning on Bob's output. -/
structure Game where
  g : Bool → Bool → Bool → Bool → ℝ
  h : Box

/-- Bob's y = 0 marginal is the same for all x₁,x₂ as in the Bell test. -/
structure Valid (P : Game) : Prop where
  ns : NoSignal P.h
  nonneg : ∀ b x u a, 0 ≤ P.g b x u a
  shared : ∀ b x u, P.g b x u false + P.g b x u true = bob P.h false b

/-- The earlier lab and Bob together cannot learn the later lab's input in
the branch asked to guess it. For order 1 then 2 the backward branch is b = 1. -/
def NoFuture (P : Game) (b : Bool) : Prop :=
  ∀ u a, P.g b false u a = P.g b true u a

def side (P : Game) (b : Bool) : ℝ :=
  (P.g b false false false + P.g b false true false +
   P.g b true false true + P.g b true true true) / 4

def guess (P : Game) : ℝ := side P false + side P true

def score (P : Game) : ℝ := guess P + chsh P.h

theorem side_bound {P : Game} (h : Valid P) (b : Bool) :
    side P b ≤ bob P.h false b := by
  unfold side
  linarith only [h.shared b false false, h.shared b false true,
    h.shared b true false, h.shared b true true, h.nonneg b false false true,
    h.nonneg b false true true, h.nonneg b true false false, h.nonneg b true true false]

theorem bob_total {p : Box} (h : NoSignal p) :
    bob p false false + bob p false true = 1 := by
  unfold bob
  linarith only [h.total false false]

theorem guess_bound {P : Game} (h : Valid P) : guess P ≤ 1 :=
  (add_le_add (side_bound h false) (side_bound h true)).trans_eq (bob_total h.ns)

/-- The backward guess is correct on exactly half its mass. -/
theorem backward {P : Game} (h : Valid P) {b : Bool} (e : NoFuture P b) :
    side P b = bob P.h false b / 2 := by
  unfold side
  rw [e false false, e true false]
  linarith only [h.shared b true false, h.shared b true true]

theorem sector_bound {P : Game} (h : Valid P) {b : Bool} (e : NoFuture P b) :
    score P ≤ 7/4 := by
  unfold score guess
  cases b
  · linarith only [backward h e, side_bound h true, bob_total h.ns, chsh_bound h.ns,
      min_le_left (bob P.h false false) (bob P.h false true)]
  · linarith only [backward h e, side_bound h false, bob_total h.ns, chsh_bound h.ns,
      min_le_right (bob P.h false false) (bob P.h false true)]

def gameMix (t : ℝ) (P Q : Game) : Game where
  g := fun b x u a => mix t (P.g b x u a) (Q.g b x u a)
  h := boxMix t P.h Q.h

theorem score_mix (t : ℝ) (P Q : Game) :
    score (gameMix t P Q) = mix t (score P) (score Q) := by
  unfold score
  change guess (gameMix t P Q) + chsh (boxMix t P.h Q.h) = _
  rw [chsh_mix]
  unfold guess side gameMix mix
  ring

/-- One setting-independent weight t mixes the two orders in both score terms.
This condition concerns the underlying tables, not just the observed score. -/
def DefiniteOrder (R : Game) : Prop :=
  ∃ (t : ℝ) (P Q : Game), 0 ≤ t ∧ t ≤ 1 ∧ Valid P ∧ NoFuture P true ∧
    Valid Q ∧ NoFuture Q false ∧ R = gameMix t P Q

theorem definite_order {R : Game} (h : DefiniteOrder R) : score R ≤ 7/4 := by
  obtain ⟨t,P,Q,ht,ht',hp,ep,hq,eq,rfl⟩ := h
  rw [score_mix]
  apply (mix_mono ht ht' (sector_bound hp ep) (sector_bound hq eq)).trans
  unfold mix
  exact le_of_eq (by ring)

/-- A deterministic order bit d sets both Bell outputs. The earlier lab sends
its input to the later one. The branch asking for a backward guess has zero mass. -/
def relay (d : Bool) : Game where
  g := fun b x _ a => if b = d ∧ a = x then 1 else 0
  h := fun _ _ b c => if b = d ∧ c = d then 1 else 0

theorem relay_valid (d : Bool) : Valid (relay d) ∧ NoFuture (relay d) (!d) ∧
    score (relay d) = 7/4 := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro y z b c
    simp only [relay]
    split <;> norm_num
  · intro y z
    cases d <;> norm_num [relay]
  · intro y b
    rfl
  · intro z c
    rfl
  · intro b x u a
    simp only [relay]
    split <;> norm_num
  · intro b x u
    cases d <;> cases b <;> cases x <;> norm_num [bob, relay]
  · intro u a
    cases d <;> simp [relay]
  · cases d <;> norm_num [score, guess, side, chsh, relay]

theorem sharp {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    DefiniteOrder (gameMix t (relay false) (relay true)) ∧
    score (gameMix t (relay false) (relay true)) = 7/4 := by
  obtain ⟨hp, ep, sp⟩ := relay_valid false
  obtain ⟨hq, eq, sq⟩ := relay_valid true
  refine ⟨⟨t, _, _, lo, hi, hp, ep, hq, eq, rfl⟩, ?_⟩
  rw [score_mix, sp, sq]
  unfold mix
  ring

/-- A fraction δ may violate every causal assumption. Its only constraint here
is the algebraic maximum of two unit scores. The mixture still uses the same
fraction in every setting. -/
theorem exceptional_fraction {P Q : Game} (h : DefiniteOrder P) (q : score Q ≤ 2)
    {δ : ℝ} (lo : 0 ≤ δ) (hi : δ ≤ 1) :
    4 * (score (gameMix δ Q P) - 7/4) ≤ δ := by
  rw [score_mix]
  have hmix := mix_mono lo hi q (definite_order h)
  unfold mix at *
  linarith only [hmix]

/-- An archive error bound on the full score requires no causal ordering
of the labs. The archive need only exist in the x₁ = x₂ = 0 subexperiment. -/
theorem archive_error {P : Game} (h : Valid P) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1)
    {p q : Box} (hp : NoSignal p) (hq : NoSignal q) (e : P.h = boxMix t p q) :
    2 * (score P - 7/4) ≤ mix t (bob p false true) (bob q false false) := by
  unfold score
  rw [e]
  linarith only [guess_bound h, archive_bound lo hi hp hq]

end ClockNetwork.OrderBound
