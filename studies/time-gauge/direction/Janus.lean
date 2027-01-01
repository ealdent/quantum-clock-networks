import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic

/- **A beginning has two directions.** In physics almost every law works the same way forwards and backwards. The map `back` turns movement around: it takes the state after some time to the state before that time. This page shows what follows for a universe that has a beginning. If the beginning itself has no direction, then everything that happens after it also happens before it, in the same way. So there is no single direction, but there are two, and both lead away from the beginning. And if one universe has a direction, then the reversed one is allowed too. -/
namespace Janus
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A law of motion `go` that `back` turns around. -/
structure Turns (go : ℝ → V → V) (back : V → V) : Prop where
  flips : ∀ x y, ⟪back x, back y⟫_ℂ = ⟪y, x⟫_ℂ
  smul : ∀ (c : ℂ) x, back (c • x) = conj c • back x
  add : ∀ x y, back (x + y) = back x + back y
  turns : ∀ t x, back (go t x) = go (-t) (back x)

/-- What the quantity `X` shows in the state `v`. -/
noncomputable def shows (X : V →L[ℂ] V) (v : V) : ℝ := (⟪v, X v⟫_ℂ).re

/-- A quantity that is the same for the reversed state, such as a position, a distance, or the presence of a record. -/
def Same (back : V → V) (X : V →L[ℂ] V) : Prop := ∀ v, back (X v) = X (back v)

variable {go : ℝ → V → V} {back : V → V}

/-- The reversed state shows the same. -/
theorem reversed (h : Turns go back) {X : V →L[ℂ] V} (same : Same back X) (v : V) : shows X (back v) = shows X v := by
  rw [shows, ← same, h.flips, ← inner_conj_symm, Complex.conj_re, shows]

/-- **Before is like after.** If the beginning `Φ` is its own reverse, everything is the same at the time `t` and at the time `-t`. -/
theorem two_ways (h : Turns go back) {Φ : V} {c : ℂ} (c1 : ‖c‖ = 1) (own : back Φ = c • Φ) (linear : ∀ t (a : ℂ) x, go t (a • x) = a • go t x) {X : V →L[ℂ] V} (same : Same back X) (t : ℝ) : shows X (go (-t) Φ) = shows X (go t Φ) := by
  have e : back (go t Φ) = c • go (-t) Φ := by rw [h.turns, own, linear]
  have k := reversed h same (go t Φ)
  have cc : conj c * c = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, c1]; simp
  rwa [e, shows, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, cc, one_mul] at k

/-- **Two directions, both away from the beginning.** What grows after the beginning also grew before it towards the past. -/
theorem away (h : Turns go back) {Φ : V} {c : ℂ} (c1 : ‖c‖ = 1) (own : back Φ = c • Φ) (linear : ∀ t (a : ℂ) x, go t (a • x) = a • go t x) {X : V →L[ℂ] V} (same : Same back X) {T : ℝ} (grows : ∀ s t, 0 ≤ s → s < t → t ≤ T → shows X (go s Φ) < shows X (go t Φ)) :
    ∀ s t, -T ≤ s → s < t → t ≤ 0 → shows X (go t Φ) < shows X (go s Φ) := fun s t hs hst ht => by
  have a := two_ways h c1 own linear same (-s)
  have b := two_ways h c1 own linear same (-t)
  rw [neg_neg] at a b
  rw [a, b]
  exact grows (-t) (-s) (by linarith) (by linarith) (by linarith)

/-- **So nothing grows all the way through.** A quantity that never shrinks on both sides of such a beginning does not change at all. -/
theorem neither (h : Turns go back) {Φ : V} {c : ℂ} (c1 : ‖c‖ = 1) (own : back Φ = c • Φ) (linear : ∀ t (a : ℂ) x, go t (a • x) = a • go t x) {X : V →L[ℂ] V} (same : Same back X) (mono : Monotone fun t => shows X (go t Φ)) (s t : ℝ) : shows X (go s Φ) = shows X (go t Φ) := by
  have k : ∀ r, 0 ≤ r → shows X (go r Φ) = shows X (go 0 Φ) := fun r hr => by
    have a := two_ways h c1 own linear same r
    have b := mono (show -r ≤ 0 by linarith)
    have d := mono hr
    simp only at b d
    exact le_antisymm (a ▸ b) d
  have all : ∀ r, shows X (go r Φ) = shows X (go 0 Φ) := fun r => by
    rcases le_total 0 r with hr | hr
    · exact k r hr
    · have a := two_ways h c1 own linear same (-r)
      rw [neg_neg] at a
      rw [a]
      exact k (-r) (by linarith)
  rw [all s, all t]

/-- **The law does not choose.** If a state does not change, its reverse does not change either. And what the first one shows in one order, the second shows in the opposite order. -/
theorem allowed (h : Turns go back) {Ψ : V} (still : ∀ t, ∃ p : ℂ, ‖p‖ = 1 ∧ go t Ψ = p • Ψ) : ∀ t, ∃ p : ℂ, ‖p‖ = 1 ∧ go t (back Ψ) = p • back Ψ := fun t => by
  obtain ⟨p, p1, hp⟩ := still (-t)
  refine ⟨conj p, by rw [Complex.norm_conj, p1], ?_⟩
  have k := h.turns (-t) Ψ
  rw [neg_neg] at k
  rw [← k, hp, h.smul]

theorem opposite (h : Turns go back) {X : V →L[ℂ] V} (same : Same back X) (Φ : V) (t : ℝ) : shows X (go t (back Φ)) = shows X (go (-t) Φ) := by
  have k := h.turns (-t) Φ
  rw [neg_neg] at k
  rw [← k, reversed h same]

#print axioms reversed
#print axioms two_ways
#print axioms away
#print axioms neither
#print axioms allowed
#print axioms opposite
end Janus
