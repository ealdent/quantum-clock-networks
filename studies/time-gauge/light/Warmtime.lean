import Onlyeven
import Evenwarm
import Eventful

/- **Warm matter in strong light has a time.** `Onlyeven` says that matter which stands still in the histories has the same chance for all its levels in them. Here this is read from the state as a whole. For the matter the mixture of the histories shows what the whole state shows. So if the levels do not have the same chance in the whole state, and the waves that act on the matter are strong in most histories, then the matter moves in the histories (`uneven_moves`, with the amount written out). Matter in ordinary thermal equilibrium at a finite temperature is of this kind, if its levels do not all have the same energy (`warm_time`). `box_warm` is the case of light and matter in a box, and `universe_warm` the case of a closed universe with a size. Among the combinations of unchanging states with one energy, in each of which the matter is uneven in one direction, those in which the matter can stand still under strong waves are rare (`rare`). -/
namespace Warmtime
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap MeasureTheory
open Inlight (Evolves)
open Waveclocks (Field law beside)
open Atomlight (beside_norm)
open Truelight (glow)
open Populated (Moving)
open Standstill Restless
open Evenmix (Whole tr tr_le tr_sub tr_swap tr_smul)
open Evenwarm (warm warm_moves)
open Onlyeven

section sums
variable {J : Type*} [Fintype J]

/-- If a sum is small on a set `S` when it is counted with the weight `σ`, and the terms outside of `S` have small bounds, then the whole sum is small. -/
theorem split_sum {d n : J → ℝ} {S : Finset J} {σ θ z b : ℝ} (σ0 : 0 < σ) (b0 : 0 ≤ b) (d0 : ∀ j, d j ≤ 2 * b * n j) (one : ∑ j, n j = 1) (most : 1 - θ ≤ ∑ j ∈ S, n j) (weighed : σ * ∑ j ∈ S, d j ≤ z) : ∑ j, d j ≤ z / σ + 2 * b * θ := by
  classical
  rw [← Finset.sum_add_sum_compl S d]
  have rest : ∑ j ∈ Sᶜ, d j ≤ 2 * b * θ := by
    refine (Finset.sum_le_sum fun j _ => d0 j).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := Finset.sum_add_sum_compl S n
    linarith
  have first : ∑ j ∈ S, d j ≤ z / σ := by rw [le_div_iff₀ σ0, mul_comm]; exact weighed
  linarith

end sums

section main
variable {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {s : Finset κ} {γ : ℝ} {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [FiniteDimensional ℂ Q] [Nontrivial Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)} {J : Type} [Fintype J] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {χ : J → Field κ W}

/-- **The waves that act on the matter are strong in the histories, up to the chance `θ`.** There is a set of histories with a chance of at least `1 - θ` together, and in each of them every wave that acts on the matter has at least the strength `σ`. The strength of a wave is the root of its number of quanta, in units of `√(N k)`. -/
def Lit (a : κ → Q →L[ℂ] Q) (s : Finset κ) (χ : J → Field κ W) (ρ : J → κ → ℝ) (σ θ : ℝ) : Prop :=
  ∃ S : Finset J, (∀ j ∈ S, ∀ k ∈ s, a k ≠ 0 → σ ≤ ρ j k) ∧ 1 - θ ≤ ∑ j ∈ S, ‖χ j‖ ^ 2

/-- **Matter whose levels do not have the same chance in the whole state moves in the histories.** The state `Φ` is a mixture of histories `χ j` up to the time `T`, in which the waves go on and the matter obeys Schrödinger's equation (`Moving`, up to the error `δ`). Let the waves that act on the matter have at least the strength `σ` in these histories, up to the chance `θ` (`Lit`), and let the matter change by at most `y` in them (`Calm`). Then in the state `Φ` itself the mean of every quantity `X` of the matter is its even mean, up to `K (y + δ) / σ + δ + 2 θ`. So if the matter is further from the even state than this, it changes by more than `y`. -/
def Unevenmoves (f : κ → ℝ) (s : Finset κ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (a : κ → Q →L[ℂ] Q) (N : κ → ℕ) (Φ : Field κ W) (T δ K : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), Moving f R U (fun k => E (a k)) N s Φ T δ χ w ρ ∧
    ∀ σ θ y : ℝ, 0 < σ → σ ≤ 1 → Lit a s χ ρ σ θ → Calm U E χ T y → ∀ X : Q →L[ℂ] Q, ‖⟪Φ, beside (E X) Φ⟫_ℂ - tr X / Module.finrank ℂ Q‖ ≤ (K * (y + δ) / σ + δ + 2 * θ) * ‖X‖

omit [CompleteSpace Q] [Nontrivial Q] in
/-- The even mean of a quantity is not larger than the quantity. -/
theorem even_le (X : Q →L[ℂ] Q) : ‖tr X / Module.finrank ℂ Q‖ ≤ ‖X‖ := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ Q) with z | p
  · rw [z, Nat.cast_zero, div_zero, norm_zero]; exact norm_nonneg X
  · have d0 : (0 : ℝ) < Module.finrank ℂ Q := by exact_mod_cast p
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ d0, mul_comm]
    exact tr_le X

omit [DecidableEq κ] [Nontrivial Q] in
/-- **From the histories to the whole state.** This is the step that `uneven_moves` adds to `Onlyeven.only_even`. -/
theorem whole_state {R : ℝ → W ≃ₗᵢ[ℂ] W} {a : κ → Q →L[ℂ] Q} {N : κ → ℕ} {Φ : Field κ W} {T δ K : ℝ} {w : J → κ → ℂ} {ρ : J → κ → ℝ} (hE : Inside E) (T0 : 0 ≤ T) (δ0 : 0 ≤ δ) (mov : Moving f R U (fun k => E (a k)) N s Φ T δ χ w ρ)
    (told : ∀ y, Calm U E χ T y → ∀ r : J → ℝ, (∀ j, 0 ≤ r j) → (∀ j, r j ≤ 1) → (∀ j, ∀ k ∈ s, a k ≠ 0 → r j ≤ ρ j k) → ∀ t, 0 ≤ t → t ≤ T → Even U E χ r (K * (y + δ)) t)
    {σ θ y : ℝ} (σ0 : 0 < σ) (σ1 : σ ≤ 1) (bright : Lit a s χ ρ σ θ) (calm : Calm U E χ T y) (X : Q →L[ℂ] Q) : ‖⟪Φ, beside (E X) Φ⟫_ℂ - tr X / Module.finrank ℂ Q‖ ≤ (K * (y + δ) / σ + δ + 2 * θ) * ‖X‖ := by
  classical
  obtain ⟨S, strong, most⟩ := bright
  set c : ℂ := tr X / Module.finrank ℂ Q with hc
  have c1 : ‖c‖ ≤ ‖X‖ := even_le X
  let m : J → ℂ := fun j => mean U (χ j) (beside (E X)) 0
  let d : J → ℝ := fun j => ‖m j - (‖χ j‖ : ℂ) ^ 2 * c‖
  have ev := told y calm (fun j => if j ∈ S then σ else 0) (fun j => by dsimp only; split <;> linarith) (fun j => by dsimp only; split <;> linarith) (fun j k hk ak => by
    dsimp only
    split
    · next hj => exact strong j hj k hk ak
    · exact (mov.strengths j k).1) 0 le_rfl T0 X
  have weighed : σ * ∑ j ∈ S, d j ≤ K * (y + δ) * ‖X‖ := by
    refine le_trans (le_of_eq ?_) ev
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  have big : ‖beside (κ := κ) (E X)‖ ≤ ‖X‖ := (beside_norm _).trans (hE.small X)
  have each : ∀ j, d j ≤ 2 * ‖X‖ * ‖χ j‖ ^ 2 := fun j => by
    have h1 : ‖m j‖ ≤ ‖X‖ * ‖χ j‖ ^ 2 := (mean_le (χ j) (beside (E X)) 0).trans (mul_le_mul_of_nonneg_right big (sq_nonneg _))
    have h2 : ‖(‖χ j‖ : ℂ) ^ 2 * c‖ ≤ ‖X‖ * ‖χ j‖ ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, norm_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right c1 (sq_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith)
  have all := split_sum σ0 (norm_nonneg X) each mov.chances most weighed
  have shown : ‖∑ j, m j - ⟪Φ, beside (E X) Φ⟫_ℂ‖ ≤ δ * ‖X‖ := (mov.shows 0 le_rfl T0 (E X)).trans (mul_le_mul_of_nonneg_left (hE.small X) δ0)
  have one : ∑ j, (‖χ j‖ : ℂ) ^ 2 = 1 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) mov.chances
    push_cast at this
    exact this
  have key : ⟪Φ, beside (E X) Φ⟫_ℂ - c = ∑ j, (m j - (‖χ j‖ : ℂ) ^ 2 * c) - (∑ j, m j - ⟪Φ, beside (E X) Φ⟫_ℂ) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, one, one_mul]
    ring
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  have sum : ‖∑ j, (m j - (‖χ j‖ : ℂ) ^ 2 * c)‖ ≤ ∑ j, d j := norm_sum_le _ _
  have e : (K * (y + δ) / σ + δ + 2 * θ) * ‖X‖ = K * (y + δ) * ‖X‖ / σ + 2 * ‖X‖ * θ + δ * ‖X‖ := by ring
  rw [e]
  linarith

/-- **Matter that is not even in the whole state moves in the histories.** The matter has finitely many levels, the energy `h` and the interactions `a k` with the waves of `s`, which have different frequencies, and no part of it is left alone (`Whole`). Then there is a number `K` with the following property. For every error `δ` there are a time `T` and a number `N₀` of quanta. *Every* state `Φ` that never changes is of the kind `Unevenmoves`, if the waves are measured in units of at least `N₀` quanta.

So the matter changes in the histories by at least `σ (D - δ - 2 θ) / K - δ`. Here `D` is the distance of the matter from the even state in `Φ`, and `σ` and `θ` say how strong the waves are in the histories (`Lit`). -/
theorem uneven_moves (ap : Apart f s γ) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) (whole : Whole (deeds h a s)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧ ∃ N₀ : ℕ, ∀ (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W),
    Inside E → (∀ v, Continuous fun t => R t v) → (∀ B, Rate R (E B) (E (Complex.I • acts h B))) → (Evolves (law f R) U fun _ => glow (fun k => E (a k)) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → Unevenmoves f s R U E a N Φ T δ K := by
  obtain ⟨K, K0, all⟩ := only_even (W := W) ap h a whole
  refine ⟨K, K0, fun δ δ0 => ?_⟩
  obtain ⟨T, T0, N₀, all⟩ := all δ δ0
  refine ⟨T, T0, N₀, fun E R U N Φ hE cont rate hU one rest big => ?_⟩
  obtain ⟨J, i, χ, w, ρ, mov, told⟩ := all E R U N Φ hE cont rate hU one rest big
  exact ⟨J, i, χ, w, ρ, mov, fun σ θ y σ0 σ1 bright calm X => whole_state hE T0.le δ0.le mov told σ0 σ1 bright calm X⟩

omit [Countable κ] [DecidableEq κ] [Nontrivial Q] in
/-- **Warm matter is not even.** The matter is in thermal equilibrium at a finite temperature (`β ≠ 0`), and its levels do not all have the same energy. If nothing leaves a part of it alone, there is a quantity whose even mean is zero and whose thermal mean is not. -/
theorem warm_uneven {h : Q →L[ℂ] Q} (self : adjoint h = h) (a : κ → Q →L[ℂ] Q) (whole : Whole (deeds h a s)) {β : ℝ} (β0 : β ≠ 0) (levels : ∀ c : ℂ, h ≠ c • (1 : Q →L[ℂ] Q)) : ∃ X : Q →L[ℂ] Q, tr X = 0 ∧ warm β h X ≠ 0 := by
  have e : (fun o : Option {k // k ∈ s} => o.elim h fun k => a k.1) = deeds h a s := funext fun o => by cases o <;> rfl
  obtain ⟨i, B, ne⟩ := warm_moves (g := fun k : {k // k ∈ s} => a k.1) (ContinuousLinearMap.isSelfAdjoint_iff'.mpr self) β0 levels (e ▸ whole)
  exact ⟨_, by rw [tr_sub, tr_swap, sub_self], ne⟩

/-- **Warm matter in strong light has a time.** The matter has finitely many levels, which do not all have the same energy, and nothing leaves a part of it alone. Take a temperature that is not infinite (`β ≠ 0`) and a strength `σ` of the waves. Then there are a number `c > 0`, a time `T` and a number `N₀` of quanta with the following property. *Every* state `Φ` that never changes is a mixture of histories up to the time `T`, in which the waves go on and the matter obeys Schrödinger's equation, if the waves are measured in units of at least `N₀` quanta. Suppose that

* in the state `Φ` the matter has its thermal means up to `c`, and
* the waves that act on the matter have at least the strength `σ` in the histories, up to the chance `c`.

Then some quantity `B` of the matter with a size of at most one changes by more than `c` in these histories, at some time up to `T`. The change is added up over the histories.

The matter can be a part of something larger, for example of a universe with a size. `E` puts the quantities of the matter into it, and `R` is the law of the larger thing without the light. -/
theorem warm_time (ap : Apart f s γ) {h : Q →L[ℂ] Q} (self : adjoint h = h) (a : κ → Q →L[ℂ] Q) (whole : Whole (deeds h a s)) {β : ℝ} (β0 : β ≠ 0) (levels : ∀ c : ℂ, h ≠ c • (1 : Q →L[ℂ] Q)) {σ : ℝ} (σ0 : 0 < σ) (σ1 : σ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, 0 < T ∧ ∃ N₀ : ℕ, ∀ (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W),
    Inside E → (∀ v, Continuous fun t => R t v) → (∀ B, Rate R (E B) (E (Complex.I • acts h B))) → (Evolves (law f R) U fun _ => glow (fun k => E (a k)) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) →
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), Moving f R U (fun k => E (a k)) N s Φ T c χ w ρ ∧
      ((∀ X : Q →L[ℂ] Q, ‖⟪Φ, beside (E X) Φ⟫_ℂ - warm β h X‖ ≤ c * ‖X‖) → Lit a s χ ρ σ c → ∃ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ c < stir (fun _ => U) χ (beside (E B)) t) := by
  obtain ⟨X, t0, w0⟩ := warm_uneven self a whole β0 levels
  have X0 : 0 < ‖X‖ := norm_pos_iff.mpr fun z => w0 (by rw [z, warm, mul_zero, ← zero_smul ℂ (0 : Q →L[ℂ] Q), tr_smul, zero_mul, zero_div])
  obtain ⟨K, K0, all⟩ := uneven_moves (W := W) ap h a whole
  set D := ‖warm β h X‖ / ‖X‖ with hD
  have D0 : 0 < D := div_pos (norm_pos_iff.mpr w0) X0
  have p : 0 < 8 + 4 * K / σ := by positivity
  set c := D / (8 + 4 * K / σ) with hc
  have c0 : 0 < c := div_pos D0 p
  obtain ⟨T, T0, N₀, all⟩ := all c c0
  refine ⟨c, c0, T, T0, N₀, fun E R U N Φ hE cont rate hU one rest big => ?_⟩
  obtain ⟨J, i, χ, w, ρ, mov, told⟩ := all E R U N Φ hE cont rate hU one rest big
  refine ⟨J, i, χ, w, ρ, mov, fun therm bright => ?_⟩
  by_contra no
  push_neg at no
  have u := told σ c c σ0 σ1 bright no X
  rw [t0, zero_div, sub_zero] at u
  have v := therm X
  rw [norm_sub_rev] at v
  have tri := norm_le_norm_add_norm_sub' (warm β h X) ⟪Φ, beside (E X) Φ⟫_ℂ
  have eD : ‖warm β h X‖ = D * ‖X‖ := by rw [hD, div_mul_cancel₀ _ X0.ne']
  have eC : D = c * (8 + 4 * K / σ) := by rw [hc, div_mul_cancel₀ _ p.ne']
  have le : D * ‖X‖ ≤ (K * (c + c) / σ + c + 2 * c + c) * ‖X‖ := by rw [← eD]; linarith
  have le' := le_of_mul_le_mul_right le X0
  have half : K * (c + c) / σ + c + 2 * c + c = c * (8 + 4 * K / σ) / 2 := by ring
  rw [half, ← eC] at le'
  linarith

/-- **Light and warm matter in a box.** Every state of the light and the matter that never changes, in which the matter is warm and the waves that act on it are strong, has histories in which the matter changes. -/
theorem box_warm (ap : Apart f s γ) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) (whole : Whole (deeds h a s)) {β : ℝ} (β0 : β ≠ 0) (levels : ∀ c : ℂ, h ≠ c • (1 : Q →L[ℂ] Q)) {σ : ℝ} (σ0 : 0 < σ) (σ1 : σ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, 0 < T ∧ ∃ N₀ : ℕ, ∀ (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (U : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q) (N : κ → ℕ) (Φ : Field κ Q),
    Behind P h → (Evolves (law f P) U fun _ => glow a N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) →
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ Q) (w : J → κ → ℂ) (ρ : J → κ → ℝ), Moving f P U a N s Φ T c χ w ρ ∧
      ((∀ X : Q →L[ℂ] Q, ‖⟪Φ, beside X Φ⟫_ℂ - warm β h X‖ ≤ c * ‖X‖) → Lit a s χ ρ σ c → ∃ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ c < stir (fun _ => U) χ (beside B) t) := by
  by_cases self : adjoint h = h
  · obtain ⟨c, c0, T, T0, N₀, all⟩ := warm_time (W := Q) ap self a whole β0 levels σ0 σ1
    exact ⟨c, c0, T, T0, N₀, fun P U N Φ e hU one rest big => all (fun B => B) P U N Φ inside_self e.cont (rate_of e.self e.moves) hU one rest big⟩
  · exact ⟨1, one_pos, 1, one_pos, 0, fun P U N Φ e => absurd e.self self⟩

/-- **A closed universe with warm matter.** Its size, the light and the matter are in *any* state that never changes. If the matter is warm in it and the waves that act on the matter are strong, the matter changes in the histories. `sizes P` is the law of the size and the matter without the light. The energy of the size counts with the opposite sign, as in general relativity. -/
theorem universe_warm (ap : Apart f s γ) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) (whole : Whole (deeds h a s)) {β : ℝ} (β0 : β ≠ 0) (levels : ∀ c : ℂ, h ≠ c • (1 : Q →L[ℂ] Q)) {σ : ℝ} (σ0 : 0 < σ) (σ1 : σ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, 0 < T ∧ ∃ N₀ : ℕ, ∀ (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (N : κ → ℕ) (Φ : Field κ (Field Unit Q)),
    Behind P h → (Evolves (law f (Populated.sizes P)) U fun _ => glow (Populated.does a) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) →
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ (Field Unit Q)) (w : J → κ → ℂ) (ρ : J → κ → ℝ), Moving f (Populated.sizes P) U (Populated.does a) N s Φ T c χ w ρ ∧
      ((∀ X : Q →L[ℂ] Q, ‖⟪Φ, beside (beside X) Φ⟫_ℂ - warm β h X‖ ≤ c * ‖X‖) → Lit a s χ ρ σ c → ∃ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ c < stir (fun _ => U) χ (beside (beside B)) t) := by
  by_cases self : adjoint h = h
  · obtain ⟨c, c0, T, T0, N₀, all⟩ := warm_time (W := Field Unit Q) ap self a whole β0 levels σ0 σ1
    exact ⟨c, c0, T, T0, N₀, fun P U N Φ e hU one rest big => all (fun B => beside B) (Populated.sizes P) U N Φ inside_beside (Lawstands.field_cont e.cont) (fun B => rate_beside (rate_of e.self e.moves B)) hU one rest big⟩
  · exact ⟨1, one_pos, 1, one_pos, 0, fun P U N Φ e => absurd e.self self⟩

end main

section less
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A quantity less a number. -/
def less (B : V →L[ℂ] V) (c : ℂ) : V →L[ℂ] V := B - c • (1 : V →L[ℂ] V)

/-- In a state of length one its mean is the mean of the quantity less the number. -/
theorem less_at (B : V →L[ℂ] V) (c : ℂ) {v : V} (v1 : ‖v‖ = 1) : ⟪v, less B c v⟫_ℂ = ⟪v, B v⟫_ℂ - c := by
  show ⟪v, B v - c • v⟫_ℂ = _
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, v1]
  simp

theorem less_le {B : V →L[ℂ] V} {c : ℂ} {b : ℝ} (hB : ‖B‖ ≤ b) (hc : ‖c‖ ≤ b) : ‖less B c‖ ≤ 2 * b := by
  refine (norm_sub_le B (c • (1 : V →L[ℂ] V))).trans ?_
  have h2 : ‖c • (1 : V →L[ℂ] V)‖ ≤ b := by
    rw [norm_smul]
    exact (mul_le_mul hc ContinuousLinearMap.norm_id_le (norm_nonneg _) ((norm_nonneg c).trans hc)).trans_eq (mul_one _)
  linarith

end less

section rare
variable {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {s : Finset κ} {γ : ℝ} {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [FiniteDimensional ℂ Q] [Nontrivial Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **In the state `Φ` the matter cannot stand still under strong waves**, as far as belongs to the distance `m` from the even state. `Φ` is a mixture of histories as in `Unevenmoves`. If the waves that act on the matter have at least the strength `σ` in them, up to the chance `θ`, and the matter changes by at most `y`, then `(K (y + δ) / σ + δ + 2 θ) ‖X‖` is more than `m`. So the matter changes by more than every `y` for which this number is at most `m`. -/
def Stirs (f : κ → ℝ) (s : Finset κ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (a : κ → Q →L[ℂ] Q) (N : κ → ℕ) (T δ K : ℝ) (X : Q →L[ℂ] Q) (m : ℝ) (Φ : Field κ W) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), Moving f R U (fun k => E (a k)) N s Φ T δ χ w ρ ∧
    ∀ σ θ y : ℝ, 0 < σ → σ ≤ 1 → Lit a s χ ρ σ θ → Calm U E χ T y → m < (K * (y + δ) / σ + δ + 2 * θ) * ‖X‖

/-- **States in which matter can stand still under strong waves are rare, where the matter is uneven.** The matter has finitely many levels and no part of it is left alone, and `K`, `T` and `N₀` are the numbers of `uneven_moves`. `u` is a list of `D ≥ 2` states of light and matter at right angles. None of them ever changes, and they have one energy. In each of them the mean of the quantity `X` of the matter is above its even mean, by at least `m`. Take all combinations of these states of length one, with the average that prefers none. The share of the combinations in which the matter can stand still under strong waves, as far as belongs to `m - η`, is at most `4 ‖X‖ ^ 2 / ((D - 1) η ^ 2)`. -/
theorem rare (ap : Apart f s γ) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) (whole : Whole (deeds h a s)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧ ∃ N₀ : ℕ, ∀ (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ),
    Inside E → (∀ v, Continuous fun t => R t v) → (∀ B, Rate R (E B) (E (Complex.I • acts h B))) → (Evolves (law f R) U fun _ => glow (fun k => E (a k)) N s) → (∀ k ∈ s, N₀ ≤ N k) →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Field κ W}, Orthonormal ℂ u → 2 ≤ Fintype.card ι → ∀ {p : ℝ → ℂ}, (∀ t i, U t (u i) = p t • u i) →
    ∀ (X : Q →L[ℂ] Q) {m : ℝ}, (∀ i, m ≤ (⟪u i, beside (E X) (u i)⟫_ℂ - tr X / Module.finrank ℂ Q).re) → ∀ {η : ℝ}, 0 < η → ∀ {ψ : EuclideanSpace ℂ ι}, ‖ψ‖ = 1 →
    (Uneventful.haar ι ψ).real {x | ¬ Stirs f s R U E a N T δ K X (m - η) (Uneventful.state u x)} ≤ 4 * ‖X‖ ^ 2 / ((Fintype.card ι - 1) * η ^ 2) := by
  obtain ⟨K, K0, all⟩ := uneven_moves (W := W) ap h a whole
  refine ⟨K, K0, fun δ δ0 => ?_⟩
  obtain ⟨T, T0, N₀, all⟩ := all δ δ0
  refine ⟨T, T0, N₀, fun E R U N hE cont rate hU big ι _ _ u hu two p rest X m each η η0 ψ one => ?_⟩
  have fair := Uneventful.haar_fair one
  have : IsProbabilityMeasure (Uneventful.haar ι ψ) := inferInstance
  set c : ℂ := tr X / Module.finrank ℂ Q with hc
  set A : Field κ W →L[ℂ] Field κ W := less (beside (E X)) c with hA
  have form : ∀ v : Field κ W, ‖v‖ = 1 → ⟪v, A v⟫_ℂ = ⟪v, beside (E X) v⟫_ℂ - c := fun v v1 => less_at _ c v1
  have small : ‖A‖ ≤ 2 * ‖X‖ := less_le ((beside_norm _).trans (hE.small X)) (even_le X)
  have D2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast two
  have pos : 0 < ((Fintype.card ι : ℝ) - 1) * η ^ 2 := mul_pos (by linarith) (pow_pos η0 2)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) ((Eventful.usual fair two hu A (fun i => by rw [form _ (hu.1 i)]; exact each i) η0).trans ?_)
  · filter_upwards [fair.unit] with x hx bad
    by_contra no
    have far : m - η < ‖⟪Uneventful.state u x, A (Uneventful.state u x)⟫_ℂ‖ := not_le.mp no
    have n1 : ‖Uneventful.state u x‖ = 1 := by
      have := Uneventful.state_norm hu x
      rw [hx] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
    obtain ⟨J, i, χ, w, ρ, mov, told⟩ := all E R U N (Uneventful.state u x) hE cont rate hU n1 (fun t => ⟨p t, Uneventful.state_rest (U := U t) (rest t) x⟩) big
    refine bad ⟨J, i, χ, w, ρ, mov, fun σ θ y σ0 σ1 bright calm => lt_of_lt_of_le far ?_⟩
    rw [form _ n1]
    exact told σ θ y σ0 σ1 bright calm X
  · refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) small 2) pos.le).trans_eq ?_
    ring

end rare

#print axioms split_sum
#print axioms even_le
#print axioms whole_state
#print axioms uneven_moves
#print axioms warm_uneven
#print axioms warm_time
#print axioms box_warm
#print axioms universe_warm
#print axioms less_at
#print axioms less_le
#print axioms rare
end Warmtime
