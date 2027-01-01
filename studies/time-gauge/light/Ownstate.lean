import Onlyeven

/- **Histories in which the matter has a state of its own.** In `Populated` a state of light and matter that never changes is a mixture of histories. In each of them the light has a phase, but the matter need not have a state of its own there. It can be entangled with other things, for example with a wave that does not act on it. Here the histories are divided further, until the matter has a state `q j` of its own in each of them (`Owned`). Then it obeys Schrödinger's equation as a single quantum system in the force of a classical wave. -/
namespace Ownstate
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn)
open Inlight (Evolves drive)
open Waveclocks (Field law beside hand)
open Truecounts (dim)
open Friedmann (step step_at)
open Populated (Moving)
open Standstill Restless Onlyeven

variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **A mixture of histories in which the matter has a state of its own.** `E` puts the quantities of the matter into the larger thing `W`, for example the matter together with the size of the universe. `R` is the law of `W` without the light, and `a k` is what the matter does when it takes a quantum out of the wave `k`. The histories are `χ j`.

* `phases`, `strengths`, `chances`, `goes`, `keeps` and `obeys` are the same as in `Populated.Moving`: in the history `j` each wave has a phase `w j k` and an amplitude `ρ j k`, the phase goes on at the frequency of the wave, and everything except the light obeys Schrödinger's equation with the force of this classical wave.
* `shows`: for every quantity `X` of the matter, the mixture shows what the state `Φ` shows, up to `ε`.
* `own`: at the time zero the matter is in the state `q j` in the history `j`, whatever everything else does. -/
structure Owned (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (a : κ → Q →L[ℂ] Q) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ W) (T ε : ℝ) {J : Type} [Fintype J] (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → Q) : Prop where
  phases : ∀ j k, ‖w j k‖ = 1
  strengths : ∀ j k, 0 ≤ ρ j k ∧ ρ j k ≤ 1
  chances : ∑ j, ‖χ j‖ ^ 2 = 1
  goes : ∀ t, 0 ≤ t → t ≤ T → ∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ ε ^ 2
  keeps : ∀ t, 0 ≤ t → t ≤ T → ∀ k ∈ s, ∑ j, ‖dim k (N k) (U t (χ j)) - (ρ j k : ℂ) • U t (χ j)‖ ^ 2 ≤ ε ^ 2
  obeys : ∀ t, 0 ≤ t → t ≤ T → ∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive (fun k => E (a k)) (fun k => -f k) s fun k => ρ j k * w j k)) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ (t * ε) ^ 2
  shows : ∀ t, 0 ≤ t → t ≤ T → ∀ X : Q →L[ℂ] Q, ‖∑ j, ⟪U t (χ j), beside (E X) (U t (χ j))⟫_ℂ - ⟪Φ, beside (E X) Φ⟫_ℂ‖ ≤ ε * ‖X‖
  unit : ∀ j, ‖q j‖ = 1
  own : ∀ j, beside (E (step (q j) (q j))) (χ j) = χ j

variable {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)} {a : κ → Q →L[ℂ] Q} {N : κ → ℕ} {s : Finset κ} {Φ : Field κ W} {T ε : ℝ} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} {q : J → Q}

omit [CompleteSpace Q] in
/-- Between two steps to its own state, a quantity is only a number. -/
theorem squeeze (q : Q) (X : Q →L[ℂ] Q) : step q q * X * step q q = ⟪q, X q⟫_ℂ • step q q := ContinuousLinearMap.ext fun v => by
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, step_at, step_at, map_smul, inner_smul_right, ContinuousLinearMap.smul_apply, step_at, smul_smul, mul_comm]

omit [CompleteSpace Q] in
theorem step_self (q : Q) [CompleteSpace Q] : adjoint (step q q) = step q q := ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => by
  rw [adjoint_inner_right, step_at, step_at, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

/-- **Where the matter has a state of its own, it shows the means of this state.** -/
theorem own_shows (hE : Inside E) {x : Field κ W} {q : Q} (own : beside (E (step q q)) x = x) (X : Q →L[ℂ] Q) : ⟪x, beside (E X) x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪q, X q⟫_ℂ := by
  have hn := hE.next (κ := κ)
  have st : adjoint (beside (κ := κ) (E (step q q))) = beside (E (step q q)) := by rw [← hn.star, step_self]
  have e : ⟪x, beside (E X) x⟫_ℂ = ⟪x, beside (E (step q q * X * step q q)) x⟫_ℂ := by
    rw [hn.mul, hn.mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, own, ← adjoint_inner_left (beside (κ := κ) (E (step q q))), st, own]
  rw [e, squeeze, hn.smul, ContinuousLinearMap.smul_apply, own, inner_smul_right, inner_self_eq_norm_sq_to_K, mul_comm]
  norm_cast

#print axioms squeeze
#print axioms step_self
#print axioms own_shows
end Ownstate
