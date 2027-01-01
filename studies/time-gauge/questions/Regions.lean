import Separated
import Particles

/- Regions of space that no longer act on each other. In a universe with a positive cosmological constant, regions that are far apart lose sight of each other for ever. Each region here has any finite number of places that act on each other, with curved space, matter, radiation, heavy fields that act on each other, and fermions. The constraint has to hold in every single region. And the space of states of the universe, the product of those of the regions, exists. -/
namespace Regions
open Kasner MeasureTheory Filter Generate Solved Stretched Founded Drift Hubble Rescale Laden Massive Fermions Separated Eachplace
open scoped InnerProductSpace Topology ComplexConjugate

section one
variable {I K S : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S] {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
variable {A L : Finset I} {p Λ : ℝ} {P : I → I → (I → ℝ) → ℝ} {G₁ G₀ D : (I → ℝ) → ℝ} {j : Many S (I ⊕ K) →ₗᵢ[ℂ] J} {Z : S → S → (I ⊕ K → ℝ) → ℂ}

/-- One region, as in `Fermions.emerges`. -/
theorem runs [Nonempty S] (c : Universe A L p Λ P G₁ G₀ D) {n : ℝ} (n0 : n < 0) (thin : Grows D (up A) n) (a : K → I → ℝ) {m : K → ℝ} (heavy : ∀ k, 4 * p * Λ * gain a k (up A) ^ 2 < m k ^ 2) {Y : (I ⊕ K → ℝ) → ℝ} (cY : Continuous Y) (weak : Weak a A Y)
    (E : S → ℝ) (cZ : ∀ s r, Continuous (Z s r)) (herm : ∀ s r x, conj (Z s r x) = Z r s x) (weakZ : ∀ s r, Weak a A fun x => ‖Z s r x‖)
    {V : ℝ → J →ₗᵢ[ℂ] J} (e : Fermions.Energy j (flux (all a P) (full A a Λ G₁ G₀ D m Y)) (fun s r x => (if s = r then (E s : ℂ) else 0) + Z s r x) V) : Runs V := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have re : ∀ x, (((Z s s x).re : ℝ) : ℂ) = Z s s x := fun x => Complex.conj_eq_iff_re.mp (herm s s x)
  have wY : Weak a A fun x => Y x + (Z s s x).re := weak.add <| by
    obtain ⟨F, i, f, B, i', C, q, N, u, g, l, b⟩ := weakZ s s
    exact ⟨F, i, f, B, i', C, q, N, u, g, l, fun x hx => by
      have := b x hx
      rw [abs_of_nonneg (norm_nonneg _)] at this
      exact (Complex.abs_re_le_norm _).trans this⟩
  have cF : Continuous (full A a Λ G₁ G₀ D m Y) := full_cont c.curve.continuous c.rest.continuous c.cont cY
  obtain ⟨v, v0, T, ζ, sa⟩ := carried (c.more (E s)) n0 thin a heavy (cY.add (Complex.continuous_re.comp (cZ s s))) wY
  have path := Fermions.reaches sa s (fun x => by
      refine Eq.trans ?_ (congrArg (fun y : ℝ => (y : ℂ)) (full_eq (A := A) (a := a) Λ G₁ (fun x => G₀ x + E s) D m (fun x => Y x + (Z s s x).re) x))
      rw [if_pos rfl]
      unfold full Hubble.energy
      push_cast
      rw [re]; ring) cF (fun r r' => continuous_const.add (cZ r r')) (fun r hr ρ => by
      simp only [if_neg hr, zero_add]
      intro N
      obtain ⟨C, C0, b⟩ := (weakZ r s).fast v0 ρ N
      refine ⟨C, C0, ?_⟩
      filter_upwards [b] with t b y hy
      have := b y hy
      rwa [Complex.norm_real, norm_norm] at this) e
  have w := e.motion
  have small : ∀ ε : ℝ, 0 < ε → ∃ x : Dom V, ‖x‖ = 1 ∧ ‖gen V x‖ ≤ ε := fun _ ε0 => Massive.null sa path ε0
  refine ⟨w, small, ?_⟩
  obtain ⟨ψ, -, still⟩ := unchanging w.none w.add w.cont small
  exact Massive.away sa path (Solved.world w.none w.add w.cont still)

end one

section many
open Observed Contents Particles

/-- **Time in every region.** Take any finite number of regions `x` that do not act on each other. In each of them there is a universe as in `Particles.emerges`: any finite number of places `Q` that act on each other, a positive cosmological constant, curved space, matter, radiation, heavy fields that act on each other, and fermions. All of this may differ from region to region.
    The constraint has to hold in every region by itself. One state obeys all of these constraints, and in every such state almost all questions tell time and law for ever, whatever the rates at which the clocks of the regions run. -/
theorem filled {X : Type*} [Fintype X] [DecidableEq X] {Q K S : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S] [Nonempty S] (a : K → Q) (b : K → Option (Fin 3))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {j : Many S ((Q × Fin 5) ⊕ K) →ₗᵢ[ℂ] H} {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J] {τ : (X → H) → J} (t : Product τ)
    {Λ : X → ℝ} (lam : ∀ x, 0 < Λ x) {W : X → Q → (Fin 2 → ℝ) → ℝ} (sW : ∀ x q, ContDiff ℝ 2 (W x q)) (w : X → Q → Q → ℝ) {M : X → Q → ℝ → ℝ} (sM : ∀ x q, ContDiff ℝ 2 (M x q)) {R : X → Q → ℝ → ℝ} (cR : ∀ x q, Continuous (R x q))
    {m : X → K → ℝ} (heavy : ∀ x k, (if b k = none then 3 / 4 else 1 / 12) * Λ x < m x k ^ 2) {U : X → Q → ℝ → (Q × Fin 5 → ℝ) → (K → ℝ) → ℝ} (cU : ∀ x q, Continuous fun y : ℝ × (Q × Fin 5 → ℝ) × (K → ℝ) => U x q y.1 y.2.1 y.2.2) {c' c : X → Q → ℝ → (Q × Fin 5 → ℝ) → ℝ} (cc' : ∀ x q, Continuous fun y : ℝ × (Q × Fin 5 → ℝ) => c' x q y.1 y.2)
    (thin' : ∀ x q ε o φ, 0 < ε → (∀ k, |φ k| ≤ 1) → |U x q ε o φ| ≤ c' x q ε o * ∑ k, (|φ k| ^ 3 + ε * |φ k| ^ 2 + ε ^ 2 * |φ k|))
    (E : X → S → ℝ) {z : X → Q → S → S → ℝ → (Q × Fin 5 → ℝ) → (K → ℝ) → ℂ} (cz : ∀ x q s r, Continuous fun y : ℝ × (Q × Fin 5 → ℝ) × (K → ℝ) => z x q s r y.1 y.2.1 y.2.2) (herm : ∀ x q s r ε o φ, conj (z x q s r ε o φ) = z x q r s ε o φ) (cc : ∀ x q, Continuous fun y : ℝ × (Q × Fin 5 → ℝ) => c x q y.1 y.2)
    (thin : ∀ x q s r ε o φ, 0 < ε → (∀ k, |φ k| ≤ 1) → ‖z x q s r ε o φ‖ ≤ c x q ε o * (ε + ∑ k, |φ k|))
    {V : X → ℝ → H →ₗᵢ[ℂ] H} (e : ∀ x, Fermions.Energy j (rest a b (Λ x) (W x) (w x) (M x) (R x) (m x) (U x)) (matrix a b (E x) (z x)) (V x)) {G : Type*} [Group G] [Fintype G] [MulAction G X] (same : ∀ (g : G) x, V (g • x) = V x) : Everywhen τ V G := by
  refine Separated.emerges t (fun x => ?_) same
  refine runs (Observed.whole (lam x) (sW x) (w x) (sM x) (cR x)) (by norm_num : (-1 : ℝ) < 0) (light_thins (cR x)) _ (fun k => ?_) (acts_cont a b (cU x)) (Contents.weak a b (cc' x) (thin' x)) (E x) (does_cont a b (cz x)) (fun s r y => ?_) (Particles.weak a b (cc x) (thin x)) (e x)
  · refine lt_of_eq_of_lt ?_ (heavy x k)
    rw [part_up]
    rcases b k with _ | i
    · rw [mark_none, if_pos rfl]; ring
    · rw [mark_some, if_neg (by simp)]; ring
  · unfold does
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => herm x q s r _ _ _

end many

#print axioms runs
#print axioms filled
end Regions
