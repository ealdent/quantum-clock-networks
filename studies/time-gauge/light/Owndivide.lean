import Ownsplit
import Ownmoves

/- **Every history can be divided until the matter has a state of its own.** `Populated.Moving` is a mixture of histories in which each wave has a phase and an amplitude. Here each history is divided by a basis of the matter in which its reduced state is diagonal (`Ownsplit.divides`). The parts are again a mixture of histories of the same kind, with the same phases and amplitudes, and in each part the matter has a state of its own at the time zero (`Ownstate.Owned`). The theorem is `divided`. It holds for matter that is a part of something larger, if each law of the matter in a classical wave can be carried to the larger thing (`lift`). `Ownfiner` gives the two cases, a box and a closed universe. -/
namespace Owndivide
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight ContinuousLinearMap
open Histories hiding push
open Accord hiding only
open Stored Waveclocks Overtones Travels Anyroom MeasureTheory
open Atomlight Truecounts Strength Truelight
open Friedmann (step)
open Onlyeven (Inside)
open Populated (Moving)
open Ownstate (Owned)
open Ownmoves

section sharp
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {X : Type*} [Fintype X]

/-- If the states `a x` are near the states `b x`, and a quantity `C` is nearly the number `c x` in `b x`, it is nearly this number in `a x`. All errors are in the mean square. -/
theorem stays_sharp {C : V →L[ℂ] V} (small : ∀ v, ‖C v‖ ≤ ‖v‖) {c : X → ℂ} (c1 : ∀ x, ‖c x‖ ≤ 1) (a b : X → V) {D d : ℝ} (D0 : 0 ≤ D) (d0 : 0 ≤ d) (near : ∑ x, ‖a x - b x‖ ^ 2 ≤ D ^ 2) (sharp : ∑ x, ‖C (b x) - c x • b x‖ ^ 2 ≤ d ^ 2) :
    ∑ x, ‖C (a x) - c x • a x‖ ^ 2 ≤ (D + d + D) ^ 2 :=
  mink3 D0 d0 D0 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun x => by
    have e : C (a x) - c x • a x = C (a x - b x) + (C (b x) - c x • b x) - c x • (a x - b x) := by
      rw [map_sub, smul_sub]
      abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (small _) le_rfl)) ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (c1 x)) near sharp near

end sharp

section family
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {X : Type*} [Fintype X]

/-- The errors of the hands and strengths in the mean square over several states. -/
theorem miss_sum (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (u : X → Field κ W) (ρ : X → κ → ℝ) (w : X → κ → ℂ) {d y : ℝ} (d0 : 0 ≤ d) (y0 : 0 ≤ y)
    (hd : ∀ k ∈ s, ∑ x, ‖dim k (N k) (u x) - (ρ x k : ℂ) • u x‖ ^ 2 ≤ d ^ 2) (hh : ∀ k ∈ s, ∑ x, ‖hand k (u x) - w x k • u x‖ ^ 2 ≤ d ^ 2) (hp : ∀ k ∈ s, ∑ x, ‖adjoint (hand (W := W) k) (u x) - conj (w x k) • u x‖ ^ 2 ≤ y ^ 2) :
    ∑ x, miss g N s (ρ x) (w x) (u x) ^ 2 ≤ ((∑ k ∈ s, ‖beside (κ := κ) (g k)‖) * (2 * d + (d + y))) ^ 2 := by
  unfold miss
  have A0 : 0 ≤ 2 * d + (d + y) := by positivity
  refine minks (g := fun k => ‖beside (κ := κ) (g k)‖) (A := 2 * d + (d + y)) (a := fun k x => 2 * ‖dim k (N k) (u x) - (ρ x k : ℂ) • u x‖ + (‖hand k (u x) - w x k • u x‖ + ‖adjoint (hand (W := W) k) (u x) - conj (w x k) • u x‖)) A0 (fun k => (beside (κ := κ) (g k)).opNorm_nonneg) (fun k x => by positivity) s fun k hk => ?_
  refine mink (by positivity) (by positivity) (fun _ => by positivity) (fun _ => le_rfl) ?_ (mink d0 y0 (fun _ => by positivity) (fun _ => le_rfl) (hh k hk) (hp k hk))
  simp only [mul_pow]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hd k hk) (by positivity)

/-- **States with sharp hands and strengths at the time zero obey Schrödinger's equation with the classical waves.** In the states `u x` the hand of each wave is the number `w x k` up to `d`, its strength is `ρ x k` up to `d`, and the reversed hand is the mirrored number up to `y`, in the mean square. Then at the time `t` the states have strayed from the laws `m x` of the classical waves by at most `t η`. -/
theorem obeys_all {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (hU : Evolves (law f R) U fun _ => glow g N s) (u : X → Field κ W) {ρ : X → κ → ℝ} (ρ1 : ∀ x k, |ρ x k| ≤ 1) {w : X → κ → ℂ} (w1 : ∀ x k, ‖w x k‖ = 1) {d y G η : ℝ} (d0 : 0 ≤ d) (y0 : 0 ≤ y)
    (hd : ∀ k ∈ s, ∑ x, ‖dim k (N k) (u x) - (ρ x k : ℂ) • u x‖ ^ 2 ≤ d ^ 2) (hh : ∀ k ∈ s, ∑ x, ‖hand k (u x) - w x k • u x‖ ^ 2 ≤ d ^ 2) (hp : ∀ k ∈ s, ∑ x, ‖adjoint (hand (W := W) k) (u x) - conj (w x k) • u x‖ ^ 2 ≤ y ^ 2)
    (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (hη : G * (2 * d + (d + y)) ≤ η) {t : ℝ} (t0 : 0 ≤ t) (m : X → ℝ → W ≃ₗᵢ[ℂ] W) (hm : ∀ x, Evolves R (m x) (drive g (fun k => -f k) s fun k => ρ x k * w x k)) :
    ∑ x, ‖U t (u x) - law f (m x) t (u x)‖ ^ 2 ≤ (t * η) ^ 2 := by
  have e : ∀ x, ‖U t (u x) - law f (m x) t (u x)‖ ^ 2 ≤ t ^ 2 * miss g N s (ρ x) (w x) (u x) ^ 2 := fun x => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (strays g N s hU (ρ1 x) (w1 x) (hm x) (u x) t0) 2
  refine (Finset.sum_le_sum fun x _ => e x).trans ?_
  rw [← Finset.mul_sum, mul_pow]
  have S0 : 0 ≤ ∑ k ∈ s, ‖beside (κ := κ) (g k)‖ := Finset.sum_nonneg fun k _ => (beside (κ := κ) (g k)).opNorm_nonneg
  refine mul_le_mul_of_nonneg_left ((miss_sum g N s u ρ w d0 y0 hd hh hp).trans (pow_le_pow_left₀ (by positivity) ?_ 2)) (sq_nonneg t)
  exact (mul_le_mul_of_nonneg_right ((Finset.sum_le_sum fun k _ => beside_norm (g k)).trans hG) (by positivity)).trans hη

end family

section divide
variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)}

/-- `Ownsplit.divides` for a state of light and something that contains the matter. -/
theorem divides_beside [FiniteDimensional ℂ Q] (hE : Inside E) (x : Field κ W) : ∃ q : Fin (Module.finrank ℂ Q) → Q, (∀ i, ‖q i‖ = 1) ∧ (∑ i, step (q i) (q i) = 1) ∧
    ∀ X : Q →L[ℂ] Q, ∑ i, ⟪beside (κ := κ) (E (step (q i) (q i))) x, beside (E X) (beside (E (step (q i) (q i))) x)⟫_ℂ = ⟪x, beside (E X) x⟫_ℂ := by
  obtain ⟨q, h⟩ := Ownsplit.divides (hE.next (κ := κ)) x
  exact ⟨q, h.unit, h.all, h.apart⟩

variable {ι : Type*} [Fintype ι]

theorem parts_beside (hE : Inside E) {q : ι → Q} (unit : ∀ i, ‖q i‖ = 1) (all : ∑ i, step (q i) (q i) = 1) (y : Field κ W) : ∑ i, ‖beside (κ := κ) (E (step (q i) (q i))) y‖ ^ 2 = ‖y‖ ^ 2 :=
  Ownsplit.parts (hE.next (κ := κ)) unit all y

/-- The parts add up to the state. -/
theorem parts_add (hE : Inside E) {q : ι → Q} (all : ∑ i, step (q i) (q i) = 1) (y : Field κ W) : ∑ i, beside (κ := κ) (E (step (q i) (q i))) y = y := by
  rw [← ContinuousLinearMap.sum_apply, ← Ownsplit.sum_inside (hE.next (κ := κ)), all, (hE.next (κ := κ)).one, ContinuousLinearMap.one_apply]

/-- **The parts keep the error of everything that the matter does not disturb.** If `C` commutes with what is done to the rest, the errors of `C` in the parts add up to its error in the state. -/
theorem parts_err (hE : Inside E) {q : ι → Q} (unit : ∀ i, ‖q i‖ = 1) (all : ∑ i, step (q i) (q i) = 1) {C : Field κ W →L[ℂ] Field κ W} (com : ∀ (B : W →L[ℂ] W) y, C (beside B y) = beside B (C y)) (c : ℂ) (y : Field κ W) :
    ∑ i, ‖C (beside (E (step (q i) (q i))) y) - c • beside (κ := κ) (E (step (q i) (q i))) y‖ ^ 2 = ‖C y - c • y‖ ^ 2 := by
  rw [← parts_beside hE unit all (C y - c • y)]
  exact Finset.sum_congr rfl fun i _ => by rw [com, ← map_smul, ← map_sub]

end divide

#print axioms stays_sharp
#print axioms miss_sum
#print axioms obeys_all
#print axioms divides_beside
#print axioms parts_beside
#print axioms parts_add
#print axioms parts_err
end Owndivide
