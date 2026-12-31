import Owndivide

/- **The theorem `divided`:** every mixture of histories in moving light (`Populated.Moving`) can be divided into a mixture in which the matter has a state of its own in each history (`Ownstate.Owned`). All errors are written out. -/
namespace Owndivided
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight ContinuousLinearMap
open Histories hiding push
open Accord hiding only
open Stored Waveclocks Overtones Travels Anyroom MeasureTheory
open Owndivide
open Atomlight Truecounts Strength Truelight
open Friedmann (step)
open Onlyeven (Inside)
open Populated (Moving)
open Ownstate (Owned)
open Ownmoves

/-- Three numbers in a row. -/
theorem three (a b c p : ℂ) {x y z : ℝ} (h1 : ‖a - b‖ ≤ x) (h2 : ‖c - b‖ ≤ y) (h3 : ‖c - p‖ ≤ z) : ‖a - p‖ ≤ x + y + z := by
  have e : a - p = (a - b) - (c - b) + (c - p) := by ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)

variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [FiniteDimensional ℂ Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)}
  {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {a : κ → Q →L[ℂ] Q} {N : κ → ℕ} {s : Finset κ} {Φ : Field κ W} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ}

/-- **Every history can be divided until the matter has a state of its own.** The matter `Q` has finitely many levels and is a part of `W` (`E`). The histories `χ j` are a mixture in moving light, up to the error `ε₁` (`Moving`). Each law of the matter in a classical wave can be carried to `W` (`lift`): there is a law `μ` of `W` in this wave that turns quantities of the matter into quantities of the matter.

Then each history `χ j` is divided into the parts `beside (E (step (q (j, i)) (q (j, i)))) (χ j)`, one for each state `q (j, i)` of a basis of the matter, and these parts are a mixture of the kind `Owned`: the phases and amplitudes of the waves are those of the history `χ j`, the matter is in the state `q (j, i)` at the time zero, and it obeys Schrödinger's equation with the same classical wave. The parts add up to the history, and their chances add up to its chance.

The errors: `y` bounds the error of the reversed hands, `y ^ 2 ≥ ε₁ ^ 2 + 2 ε₁`. The parts obey Schrödinger's equation up to `t η` with `η = G (3 ε₁ + y)`, and the other errors are at most `2 T η + 2 T ε₁ + ε₁`. All of them are at most `ε`. -/
theorem divided (hE : Inside E) {T G ε ε₁ y η : ℝ} (T0 : 0 ≤ T) (e1 : 0 ≤ ε₁) (y0 : 0 ≤ y) (hy : ε₁ ^ 2 + 2 * ε₁ ≤ y ^ 2) (n0 : 0 ≤ η) (hη : G * (2 * ε₁ + (ε₁ + y)) ≤ η) (he : η ≤ ε) (hs : 2 * T * η + 2 * T * ε₁ + ε₁ ≤ ε)
    (hU : Evolves (law f R) U fun _ => glow (fun k => E (a k)) N s)
    (lift : ∀ c : κ → ℂ, (∀ k, ‖c k‖ ≤ 1) → ∃ μ : ℝ → W ≃ₗᵢ[ℂ] W, Evolves R μ (drive (fun k => E (a k)) (fun k => -f k) s c) ∧ ∀ (t : ℝ) (X : Q →L[ℂ] Q), ∃ X' : Q →L[ℂ] Q, ∀ z, E X (μ t z) = μ t (E X' z))
    (hG : ∑ k ∈ s, ‖a k‖ ≤ G) (h : Moving f R U (fun k => E (a k)) N s Φ T ε₁ χ w ρ) :
    ∃ q : J × Fin (Module.finrank ℂ Q) → Q, Owned f R U E a N s Φ T ε (fun x => beside (E (step (q x) (q x))) (χ x.1)) (fun x => w x.1) (fun x => ρ x.1) q ∧ (∀ j, ∑ i, ‖beside (κ := κ) (E (step (q (j, i)) (q (j, i)))) (χ j)‖ ^ 2 = ‖χ j‖ ^ 2) ∧ ∀ j, ∑ i, beside (κ := κ) (E (step (q (j, i)) (q (j, i)))) (χ j) = χ j := by
  choose q unit all apart using fun j => divides_beside (κ := κ) hE (χ j)
  set u : J × Fin (Module.finrank ℂ Q) → Field κ W := fun x => beside (E (step (q x.1 x.2) (q x.1 x.2))) (χ x.1) with hu
  have ρ1 : ∀ j k, |ρ j k| ≤ 1 := fun j k => abs_le.mpr ⟨by linarith [(h.strengths j k).1], (h.strengths j k).2⟩
  have hG' : ∑ k ∈ s, ‖E (a k)‖ ≤ G := (Finset.sum_le_sum fun k _ => hE.small (a k)).trans hG
  have hS := true_strong (f := f) (R := R) (fun k => E (a k)) N s (η := ∑ k ∈ s, √(1 / (N k : ℝ))) (fun k hk => Finset.single_le_sum (f := fun k => √(1 / (N k : ℝ))) (fun _ _ => Real.sqrt_nonneg _) hk) hU
  have full : ∀ k, hand (W := W) k * adjoint (hand (W := W) k) = 1 := hS.full
  have small : ∀ k, ‖hand (κ := κ) (W := W) k‖ ≤ 1 := hS.small
  -- the time zero, for the histories
  have zh : ∀ k ∈ s, ∑ j, ‖hand k (χ j) - w j k • χ j‖ ^ 2 ≤ ε₁ ^ 2 := fun k hk => by
    have := h.goes 0 le_rfl T0 k hk
    simpa only [hU.start, hand_after] using this
  have zd : ∀ k ∈ s, ∑ j, ‖dim k (N k) (χ j) - (ρ j k : ℂ) • χ j‖ ^ 2 ≤ ε₁ ^ 2 := fun k hk => by
    have := h.keeps 0 le_rfl T0 k hk
    simpa only [hU.start, dim_after] using this
  have zp : ∀ k ∈ s, ∑ j, ‖adjoint (hand (W := W) k) (χ j) - conj (w j k) • χ j‖ ^ 2 ≤ y ^ 2 := fun k hk =>
    (back_sum (full k) (small k) χ h.chances (fun j => h.phases j k) e1 (zh k hk)).trans hy
  -- the time zero, for the parts
  have uh : ∀ k ∈ s, ∑ x, ‖hand k (u x) - w x.1 k • u x‖ ^ 2 ≤ ε₁ ^ 2 := fun k hk => by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun j _ => parts_err hE (unit j) (all j) (fun B y => hand_beside B k y) (w j k) (χ j)).trans_le (zh k hk)
  have ud : ∀ k ∈ s, ∑ x, ‖dim k (N k) (u x) - (ρ x.1 k : ℂ) • u x‖ ^ 2 ≤ ε₁ ^ 2 := fun k hk => by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun j _ => parts_err hE (unit j) (all j) (fun B y => dim_beside B k (N k) y) (ρ j k : ℂ) (χ j)).trans_le (zd k hk)
  have up : ∀ k ∈ s, ∑ x, ‖adjoint (hand (W := W) k) (u x) - conj (w x.1 k) • u x‖ ^ 2 ≤ y ^ 2 := fun k hk => by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun j _ => parts_err hE (unit j) (all j) (fun B y => put_beside B k y) (conj (w j k)) (χ j)).trans_le (zp k hk)
  have uu : ∑ x, ‖u x‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun j _ => parts_beside hE (unit j) (all j) (χ j)).trans h.chances
  -- the parts obey Schrödinger's equation
  have ob : ∀ t, 0 ≤ t → ∀ m : J × Fin (Module.finrank ℂ Q) → ℝ → W ≃ₗᵢ[ℂ] W, (∀ x : J × Fin (Module.finrank ℂ Q), Evolves R (m x) (drive (fun k => E (a k)) (fun k => -f k) s fun k => (ρ x.1 k : ℂ) * w x.1 k)) → ∑ x, ‖U t (u x) - law f (m x) t (u x)‖ ^ 2 ≤ (t * η) ^ 2 := fun t t0 m hm =>
    obeys_all (fun k => E (a k)) N s hU u (ρ := fun x => ρ x.1) (fun x k => ρ1 x.1 k) (w := fun x => w x.1) (fun x k => h.phases x.1 k) e1 y0 ud uh up hG' hη t0 m hm
  choose μ hμ hX using fun j => lift (fun k => ρ j k * w j k) (h.force_le j)
  have obμ : ∀ t, 0 ≤ t → ∑ x, ‖U t (u x) - law f (μ x.1) t (u x)‖ ^ 2 ≤ (t * η) ^ 2 := fun t t0 => ob t t0 (fun x => μ x.1) fun x => hμ x.1
  have num : ∀ t, 0 ≤ t → t ≤ T → t * η + ε₁ + t * η ≤ ε := fun t t0 tT => by
    nlinarith [mul_le_mul_of_nonneg_right tT n0, mul_nonneg T0 e1]
  refine ⟨fun x => q x.1 x.2, { phases := fun x k => h.phases x.1 k, strengths := fun x k => h.strengths x.1 k, chances := uu, goes := ?_, keeps := ?_, obeys := ?_, shows := ?_, unit := fun x => unit x.1 x.2, own := fun x => Ownsplit.ask_twice (hE.next (κ := κ)) (unit x.1 x.2) (χ x.1) }, fun j => parts_beside hE (unit j) (all j) (χ j), fun j => parts_add hE (all j) (χ j)⟩
  · intro t t0 tT k hk
    have st := stays_sharp (V := Field κ W) (C := hand (W := W) k) (fun v => hand_small k v) (c := fun x : J × Fin (Module.finrank ℂ Q) => w x.1 k * turn (-f k * t)) (fun x => le_of_eq (by rw [norm_mul, h.phases, turn_norm, mul_one])) (fun x => U t (u x)) (fun x => law f (μ x.1) t (u x)) (mul_nonneg t0 n0) e1 (obμ t t0) (by simpa only [hand_after] using uh k hk)
    exact st.trans (pow_le_pow_left₀ (by positivity) (num t t0 tT) 2)
  · intro t t0 tT k hk
    have st := stays_sharp (V := Field κ W) (C := dim (W := W) k (N k)) (fun v => dim_small k (N k) v) (c := fun x : J × Fin (Module.finrank ℂ Q) => (ρ x.1 k : ℂ)) (fun x => by rw [Complex.norm_real]; exact ρ1 x.1 k) (fun x => U t (u x)) (fun x => law f (μ x.1) t (u x)) (mul_nonneg t0 n0) e1 (obμ t t0) (by simpa only [dim_after] using ud k hk)
    exact st.trans (pow_le_pow_left₀ (by positivity) (num t t0 tT) 2)
  · intro t t0 tT m hm
    exact (ob t t0 m hm).trans (pow_le_pow_left₀ (mul_nonneg t0 n0) (mul_le_mul_of_nonneg_left he t0) 2)
  · intro t t0 tT X
    choose X' hX' using fun j => hX j t X
    have Bn : ‖beside (κ := κ) (E X)‖ ≤ ‖X‖ := (hE.next (κ := κ)).small X
    have B0 : 0 ≤ ‖beside (κ := κ) (E X)‖ := (beside (κ := κ) (E X)).opNorm_nonneg
    have inL : ∀ j (v : Field κ W), ⟪law f (μ j) t v, beside (E X) (law f (μ j) t v)⟫_ℂ = ⟪v, beside (E (X' j)) v⟫_ℂ := fun j v => by
      rw [law_beside (hX' j) v, LinearIsometryEquiv.inner_map_map]
    have sB : ∑ x, ⟪law f (μ x.1) t (u x), beside (E X) (law f (μ x.1) t (u x))⟫_ℂ = ∑ j, ⟪law f (μ j) t (χ j), beside (E X) (law f (μ j) t (χ j))⟫_ℂ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [inL]
      exact apart j (X' j)
    have sA := near_sum (beside (κ := κ) (E X)) (u := fun x => U t (u x)) (v := fun x => law f (μ x.1) t (u x)) (mul_nonneg t0 n0) (by simp only [LinearIsometryEquiv.norm_map]; exact uu.le) (by simp only [LinearIsometryEquiv.norm_map]; exact uu.le) (obμ t t0)
    have sC := near_sum (beside (κ := κ) (E X)) (u := fun j => U t (χ j)) (v := fun j => law f (μ j) t (χ j)) (mul_nonneg t0 e1) (by simp only [LinearIsometryEquiv.norm_map]; exact h.chances.le) (by simp only [LinearIsometryEquiv.norm_map]; exact h.chances.le) (h.obeys t t0 tT μ hμ)
    have sD := h.shows t t0 tT (E X)
    rw [sB] at sA
    refine (three _ _ _ _ sA sC sD).trans ?_
    have k1 : 2 * (t * η) * ‖beside (κ := κ) (E X)‖ ≤ 2 * (T * η) * ‖X‖ := mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_right tT n0]) Bn B0 (by positivity)
    have k2 : 2 * (t * ε₁) * ‖beside (κ := κ) (E X)‖ ≤ 2 * (T * ε₁) * ‖X‖ := mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_right tT e1]) Bn B0 (by positivity)
    have k3 : ε₁ * ‖E X‖ ≤ ε₁ * ‖X‖ := mul_le_mul_of_nonneg_left (hE.small X) e1
    have k4 := mul_le_mul_of_nonneg_right hs (norm_nonneg X)
    linarith

#print axioms three
#print axioms divided
end Owndivided
