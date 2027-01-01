import Eachbody
import Howstrong

/- **The light at the place of a body.** `intensity` is how strongly the light of one frequency acts on a body in a given state of light and matter. For a small antenna it is the mean intensity of this light at the place of the antenna. It is a property of the state and needs no histories. Here it is compared with the histories: if the light in the histories has the amplitudes `ρ` and the phases `w`, and the body has the states `q` in them, then the mean square of what the classical force does to these states is the intensity in the histories, up to a small error (`light_same`). -/
namespace Bodylight
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Waveclocks (Field beside hand)
open Truecounts (dim strong)
open Anyroom (minks)
open Howstrong (felt)
open Friedmann (step)
open Standstill Restless Onlyeven Samepitch Ownstate Nearlykept Eachbody

variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)} {N : κ → ℕ} {s : Finset κ} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ}

/-- **How strongly the light of the frequency `v` acts on the body in the state `Φ`.** One quantum is taken out of the light, from all waves of this frequency at once, and `a k` is done to the body. This is the square of the length of the result (`Howstrong.felt`). Waves that cancel each other at the place of the body do not count. -/
noncomputable def intensity (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (a : κ → Q →L[ℂ] Q) (N : κ → ℕ) (s : Finset κ) (f : κ → ℝ) (v : ℝ) (Φ : Field κ W) : ℝ := ‖felt (fun k => E (a k)) N (s.filter fun k => f k = v) Φ‖ ^ 2

theorem felt_at (M : κ → W →L[ℂ] W) (N : κ → ℕ) (S : Finset κ) (y : Field κ W) : felt M N S y = ∑ k ∈ S, beside (M k) (hand k (dim k (N k) y)) := by
  rw [felt, ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ => rfl

theorem felt_small (M : κ → W →L[ℂ] W) (N : κ → ℕ) (S : Finset κ) (y : Field κ W) : ‖felt M N S y‖ ≤ (∑ k ∈ S, ‖M k‖) * ‖y‖ := by
  rw [felt_at, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ((beside (κ := κ) (M k)).le_opNorm _).trans ?_)
  exact mul_le_mul (Atomlight.beside_norm (M k)) ((Truecounts.hand_small k _).trans (Truecounts.dim_small k (N k) y)) (norm_nonneg _) (norm_nonneg _)

omit [Countable κ] in
/-- The quantities of a body can be added up before or after they are placed in the whole. -/
theorem total (hE : Inside E) (S : Finset κ) (c : κ → ℂ) (A : κ → Q →L[ℂ] Q) : E (∑ k ∈ S, c k • A k) = ∑ k ∈ S, c k • E (A k) :=
  (map_sum (⟨⟨E, hE.add⟩, fun c A => hE.smul c A⟩ : (Q →L[ℂ] Q) →ₗ[ℂ] (W →L[ℂ] W)) (fun k => c k • A k) S).trans (Finset.sum_congr rfl fun _ _ => hE.smul _ _)

/-- **In the histories the light acts as a classical force.** -/
theorem felt_near (M : κ → W →L[ℂ] W) {S : Finset κ} (hS : S ⊆ s) {G e : ℝ} (e0 : 0 ≤ e) (hM : ∑ k ∈ S, ‖M k‖ ≤ G) (ρ1 : ∀ j k, |ρ j k| ≤ 1)
    (zh : ∀ k ∈ s, ∑ j, ‖hand k (χ j) - w j k • χ j‖ ^ 2 ≤ e ^ 2) (zd : ∀ k ∈ s, ∑ j, ‖dim k (N k) (χ j) - (ρ j k : ℂ) • χ j‖ ^ 2 ≤ e ^ 2) :
    ∑ j, ‖felt M N S (χ j) - beside (κ := κ) (∑ k ∈ S, ((ρ j k : ℂ) * w j k) • M k) (χ j)‖ ^ 2 ≤ (G * (2 * e)) ^ 2 := by
  have both : ∀ k ∈ S, ∑ j, (‖dim k (N k) (χ j) - (ρ j k : ℂ) • χ j‖ + ‖hand k (χ j) - w j k • χ j‖) ^ 2 ≤ (2 * e) ^ 2 := fun k hk => by
    have a := zh k (hS hk)
    have b := zd k (hS hk)
    calc ∑ j, (‖dim k (N k) (χ j) - (ρ j k : ℂ) • χ j‖ + ‖hand k (χ j) - w j k • χ j‖) ^ 2 ≤ ∑ j, (2 * ‖dim k (N k) (χ j) - (ρ j k : ℂ) • χ j‖ ^ 2 + 2 * ‖hand k (χ j) - w j k • χ j‖ ^ 2) := Finset.sum_le_sum fun j _ => by
          nlinarith [sq_nonneg (‖dim k (N k) (χ j) - (ρ j k : ℂ) • χ j‖ - ‖hand k (χ j) - w j k • χ j‖)]
      _ ≤ (2 * e) ^ 2 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; nlinarith
  have all := minks (J := J) (a := fun k j => ‖dim k (N k) (χ j) - (ρ j k : ℂ) • χ j‖ + ‖hand k (χ j) - w j k • χ j‖) (g := fun k => ‖M k‖) (A := 2 * e) (by positivity) (fun _ => norm_nonneg _) (fun _ _ => by positivity) S both
  refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans (all.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hM (by positivity)) 2))
  have sum : beside (κ := κ) (∑ k ∈ S, ((ρ j k : ℂ) * w j k) • M k) (χ j) = ∑ k ∈ S, ((ρ j k : ℂ) * w j k) • beside (M k) (χ j) := by
    rw [total (inside_self (Q := W)).next, ContinuousLinearMap.sum_apply]
    rfl
  rw [felt_at, sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have e : beside (M k) (hand k (dim k (N k) (χ j))) - ((ρ j k : ℂ) * w j k) • beside (M k) (χ j) = beside (M k) (hand k (dim k (N k) (χ j) - (ρ j k : ℂ) • χ j) + (ρ j k : ℂ) • (hand k (χ j) - w j k • χ j)) := by
    simp only [map_add, map_sub, map_smul, smul_sub, smul_smul]
    abel
  rw [e]
  refine ((beside (κ := κ) (M k)).le_opNorm _).trans (mul_le_mul (Atomlight.beside_norm (M k)) ?_ (norm_nonneg _) (norm_nonneg _))
  refine (norm_add_le _ _).trans (add_le_add (Truecounts.hand_small k _) ?_)
  rw [norm_smul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (ρ1 j k)

/-- What a quantity of the body does to the whole, told by the means of the body. -/
theorem force_size (hE : Inside E) (F : Q →L[ℂ] Q) (y : Field κ W) : ‖beside (κ := κ) (E F) y‖ ^ 2 = (⟪y, beside (κ := κ) (E (adjoint F * F)) y⟫_ℂ).re := by
  have n := hE.next (κ := κ)
  rw [show beside (κ := κ) (E (adjoint F * F)) = adjoint (beside (E F)) * beside (E F) from (n.mul _ _).trans (by rw [n.star]), ContinuousLinearMap.mul_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- **The same light in the histories as before the division.** The histories `χ j` have one classical wave each, up to `e`. Each of them is divided into parts `u (j, i)` in which the body has the state `q (j, i)`, and the parts show what the history shows about the body. Then the mean square of what the classical force does to the states `q` is the intensity of the light at the body in the histories. -/
theorem light_same (hE : Inside E) {a : κ → Q →L[ℂ] Q} {S : Finset κ} (hS : S ⊆ s) {G e : ℝ} (G0 : 0 ≤ G) (e0 : 0 ≤ e) (aG : ∑ k ∈ S, ‖a k‖ ≤ G) (one : ∑ j, ‖χ j‖ ^ 2 = 1) (w1 : ∀ j k, ‖w j k‖ = 1) (ρ1 : ∀ j k, |ρ j k| ≤ 1)
    (zh : ∀ k ∈ s, ∑ j, ‖hand k (χ j) - w j k • χ j‖ ^ 2 ≤ e ^ 2) (zd : ∀ k ∈ s, ∑ j, ‖dim k (N k) (χ j) - (ρ j k : ℂ) • χ j‖ ^ 2 ≤ e ^ 2)
    {I : Type} [Fintype I] {u : J × I → Field κ W} {q : J × I → Q} (has : Has E u q) (parts : ∀ j X, ∑ i, ⟪u (j, i), beside (E X) (u (j, i))⟫_ℂ = ⟪χ j, beside (E X) (χ j)⟫_ℂ) :
    |∑ x, ‖u x‖ ^ 2 * ‖(∑ k ∈ S, ((ρ x.1 k : ℂ) * w x.1 k) • a k) (q x)‖ ^ 2 - ∑ j, ‖felt (fun k => E (a k)) N S (χ j)‖ ^ 2| ≤ 2 * G * (G * (2 * e)) := by
  set F : J → Q →L[ℂ] Q := fun j => ∑ k ∈ S, ((ρ j k : ℂ) * w j k) • a k with hF
  have FG : ∀ j, ‖F j‖ ≤ G := fun j => (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => by
    rw [norm_smul, norm_mul, w1, mul_one, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (ρ1 j k)).trans aG)
  have left : ∑ x, ‖u x‖ ^ 2 * ‖F x.1 (q x)‖ ^ 2 = ∑ j, ‖beside (κ := κ) (E (F j)) (χ j)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [force_size hE, ← parts j, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [own_shows hE (has.own (j, i)), Complex.re_ofReal_mul, ContinuousLinearMap.mul_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have MG : ∑ k ∈ S, ‖E (a k)‖ ≤ G := (Finset.sum_le_sum fun k _ => hE.small _).trans aG
  have near := felt_near (N := N) (fun k => E (a k)) hS e0 MG ρ1 zh zd
  have cap : ∀ X : J → Field κ W, (∀ j, ‖X j‖ ≤ G * ‖χ j‖) → ∑ j, ‖X j‖ ^ 2 ≤ G ^ 2 := fun X hX => by
    refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hX j) 2).trans_eq ?_
    simp only [mul_pow]
    rw [← Finset.mul_sum, one, mul_one]
  have c1 := cap (fun j => felt (fun k => E (a k)) N S (χ j)) fun j => (felt_small _ N S _).trans (mul_le_mul_of_nonneg_right MG (norm_nonneg _))
  have c2 := cap (fun j => beside (κ := κ) (E (F j)) (χ j)) fun j => ((beside (κ := κ) (E (F j))).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((Atomlight.beside_norm _).trans ((hE.small _).trans (FG j))) (norm_nonneg _))
  rw [left, abs_sub_comm]
  refine sizes_near G0 (by positivity) c1 c2 ?_
  simpa only [hF, total hE] using near

#print axioms felt_at
#print axioms felt_small
#print axioms total
#print axioms felt_near
#print axioms force_size
#print axioms light_same
end Bodylight
