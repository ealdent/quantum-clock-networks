import Pushed

/- **Matter with a state of its own stands still only if nothing acts on this state.** The state of light and matter is divided into histories in which the matter has a state `q j` of its own (`Ownstate.Owned`). The main theorem is `own_pushed`. If the matter hardly changes in these histories, then neither its energy nor the light of any frequency does much to the states `q j`. The bound is explicit. It holds for every such division, for any matter with finitely many levels, and for finitely many waves with any positive frequencies, which may be equal. -/
namespace Nothingacts
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn)
open Inlight (Evolves drive)
open Waveclocks (Field law beside)
open Atomlight (beside_star beside_drive carry)
open Friedmann (step)
open Standstill Restless Onlyeven Samepitch Ownstate Pushed

section owned
variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)} {a : κ → Q →L[ℂ] Q} {N : κ → ℕ} {s : Finset κ} {Φ : Field κ W} {T ε γ : ℝ} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} {q : J → Q}

omit [CompleteSpace Q] in
theorem force_le (h : Owned f R U E a N s Φ T ε χ w ρ q) (j : J) (k : κ) : ‖(ρ j k : ℂ) * w j k‖ ≤ 1 := by
  rw [norm_mul, h.phases, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.strengths j k).1]
  exact (h.strengths j k).2

omit [CompleteSpace Q] in
/-- The histories with the laws of the matter in them. -/
theorem own_laws (h : Owned f R U E a N s Φ T ε χ w ρ q) (cont : ∀ v, Continuous fun t => R t v) (T0 : 0 < T) (e0 : 0 ≤ ε) : ∃ μ : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves (law (κ := κ) f R) (law f (μ j)) (drive (fun k => beside (E (a k))) (fun k => -f k) s fun k => ρ j k * w j k)) ∧
    (∀ t, 0 ≤ t → t ≤ T → ∑ j, ‖U t (χ j) - law f (μ j) t (χ j)‖ ^ 2 ≤ (T * ε) ^ 2) ∧ ∀ X : Field κ W →L[ℂ] Field κ W, ∀ j, mean (law f (μ j)) (χ j) X 0 = mean U (χ j) X 0 := by
  obtain ⟨μ, hμ⟩ := Lawstands.wave_laws cont (fun k => E (a k)) s fun j k => (ρ j k : ℂ) * w j k
  refine ⟨μ, fun j => ?_, fun t t0 tT => (h.obeys t t0 tT μ hμ).trans (pow_le_pow_left₀ (mul_nonneg t0 e0) (mul_le_mul_of_nonneg_right tT e0) 2), fun X j => ?_⟩
  · have := carry (κ := κ) (f := f) (hμ j) (fun t => Truelight.drive_le _ _ s (force_le h j) t) fun t => by rw [beside_star, (hμ j).sym]
    simpa only [beside_drive] using this
  · have z := h.obeys 0 le_rfl T0.le μ hμ
    rw [square_zero] at z
    have n := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ((Finset.single_le_sum (f := fun j => ‖U 0 (χ j) - law f (μ j) 0 (χ j)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans z) (sq_nonneg _))
    rw [mean, mean, sub_eq_zero.mp (norm_eq_zero.mp n)]

/-- At the time zero the matter shows the means of its own state. -/
theorem own_mean (hE : Inside E) (h : Owned f R U E a N s Φ T ε χ w ρ q) (start : ∀ x, U 0 x = x) (X : Q →L[ℂ] Q) (j : J) : mean U (χ j) (beside (E X)) 0 = ((‖χ j‖ ^ 2 : ℝ) : ℂ) * ⟪q j, X (q j)⟫_ℂ := by
  rw [mean, start, own_shows hE (h.own j)]

omit [Countable κ] in
theorem force_inside (hE : Inside E) (v : ℝ) (z : κ → ℂ) : force (fun k => E (a k)) s f v z = E (force a s f v z) := by
  classical
  have zero : E 0 = 0 := by have := hE.smul 0 0; rwa [zero_smul, zero_smul] at this
  rw [force, force]
  induction s.filter (fun k => f k = v) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero]
  | insert k S hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hE.add, hE.smul, ih]

omit [Countable κ] [CompleteSpace W] in
theorem force_beside (v : ℝ) (z : κ → ℂ) (g : κ → W →L[ℂ] W) : force (fun k => beside (κ := κ) (g k)) s f v z = beside (force g s f v z) := by
  rw [force, force, Atomlight.beside_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Atomlight.beside_smul]

/-- If hardly anything happens, then the light of the frequency `f i` does hardly anything to `B` in the own states. -/
theorem own_light (hE : Inside E) (h : Owned f R U E a N s Φ T ε χ w ρ q) (cont : ∀ v, Continuous fun t => R t v) (start : ∀ x, U 0 x = x) (T0 : 0 < T) (e0 : 0 ≤ ε) {B C : Q →L[ℂ] Q} (r : Rate R (E B) (E C)) (sp : Spaced f s γ) {i : κ} (hi : i ∈ s) {Y : ℝ} (calm : ∀ t, 0 ≤ t → t ≤ T → stirred U (fun k => E (a k)) s χ (E B) (E C) (f i) t ≤ Y) :
    ∑ j, ‖χ j‖ ^ 2 * ‖⟪q j, acts (force a s f (f i) fun k => ρ j k * w j k) B (q j)⟫_ℂ‖ ≤ Y + slack (fun k => E (a k)) s (E B) (E C) T ε γ (f i) := by
  obtain ⟨μ, hμ, near, begin_⟩ := own_laws h cont T0 e0
  have fi := (sp.pos.trans_le (sp.high i hi)).le
  have k := pitch_light hμ (fun j k => force_le h j k) h.chances (rate_beside r) sp hi T0 fun t t0 tT => (bustle_near h.chances (mul_nonneg T0.le e0) (near t t0 tT) (near 0 le_rfl T0.le) fi).trans (add_le_add (calm t t0 tT) le_rfl)
  refine ((Finset.sum_congr rfl fun j _ => ?_).trans_le k).trans ?_
  · rw [begin_, force_beside, force_inside hE, acts_beside, hE.acts, own_mean hE h start, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  · rw [add_assoc]
    exact add_le_add le_rfl (slack_ge fi T0 e0 sp.pos)

/-- If hardly anything happens, then the own states would hardly change without the light either. -/
theorem own_alone (hE : Inside E) (h : Owned f R U E a N s Φ T ε χ w ρ q) (cont : ∀ v, Continuous fun t => R t v) (start : ∀ x, U 0 x = x) (T0 : 0 < T) (e0 : 0 ≤ ε) {B C : Q →L[ℂ] Q} (r : Rate R (E B) (E C)) (sp : Spaced f s γ) {Y : ℝ} (calm : ∀ t, 0 ≤ t → t ≤ T → stirred U (fun k => E (a k)) s χ (E B) (E C) 0 t ≤ Y) :
    ∑ j, ‖χ j‖ ^ 2 * ‖⟪q j, C (q j)⟫_ℂ‖ ≤ Y + slack (fun k => E (a k)) s (E B) (E C) T ε γ 0 := by
  obtain ⟨μ, hμ, near, begin_⟩ := own_laws h cont T0 e0
  have k := pitch_alone hμ (fun j k => force_le h j k) h.chances (rate_beside r) sp T0 fun t t0 tT => (bustle_near h.chances (mul_nonneg T0.le e0) (near t t0 tT) (near 0 le_rfl T0.le) le_rfl).trans (add_le_add (calm t t0 tT) le_rfl)
  refine ((Finset.sum_congr rfl fun j _ => ?_).trans_le k).trans ?_
  · rw [begin_, own_mean hE h start, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  · rw [add_assoc]
    exact add_le_add le_rfl (slack_ge le_rfl T0 e0 sp.pos)

end owned

section main
variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [FiniteDimensional ℂ Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {s : Finset κ} {γ : ℝ}

omit [CompleteSpace Q] in
/-- Adding up over the steps of a basis. -/
theorem all_steps {J : Type} [Fintype J] {p : J → ℝ} (p0 : ∀ j, 0 ≤ p j) {q : J → Q} (one : ∀ j, ‖q j‖ = 1) (A : J → Q →L[ℂ] Q) {Y : ℝ} (h : ∀ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 → ∑ j, p j * ‖⟪q j, acts (A j) B (q j)⟫_ℂ‖ ≤ Y) : ∑ j, p j * ‖pushed (A j) (q j)‖ ≤ (Module.finrank ℂ Q : ℝ) ^ 2 * Y := by
  set b := stdOrthonormalBasis ℂ Q with hb
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pushed_le b (one j) (A j)) (p0 j)).trans ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun p _ => h _ (basis_small (b.norm_eq_one p.1) (b.norm_eq_one p.2))).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

omit [FiniteDimensional ℂ Q] in
/-- The reverse of an operator does as much to the means as the operator itself. -/
theorem both_ways {J : Type} [Fintype J] {p : J → ℝ} {q : J → Q} (A : J → Q →L[ℂ] Q) {Y : ℝ} (h : ∀ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 → ∑ j, p j * ‖⟪q j, acts (A j) B (q j)⟫_ℂ‖ ≤ Y) (B : Q →L[ℂ] Q) (b1 : ‖B‖ ≤ 1) : ∑ j, p j * ‖⟪q j, acts (adjoint (A j)) B (q j)⟫_ℂ‖ ≤ Y := by
  refine (Finset.sum_congr rfl fun j _ => ?_).trans_le (h (adjoint B) ((LinearIsometryEquiv.norm_map _ _).trans_le b1))
  rw [acts_star, ContinuousLinearMap.neg_apply, inner_neg_right, norm_neg, adjoint_inner_right, ← inner_conj_symm, RCLike.norm_conj]

/-- **Matter with a state of its own stands still only if nothing acts on this state.** The matter has finitely many levels (their number is `finrank`), the energy `h` and the interactions `a k` with the waves of `s`. For every error `δ` there are a time `T` and an error `ε` with the following property. Take *any* division of a state of light and matter into histories in which the matter has a state `q j` of its own (`Owned`, up to `T` and `ε`). If every quantity of the matter with a size of at most one changes in these histories by at most `y`, added up over them (`Calm`), then

* the energy `h` of the matter does at most `(y (2 ‖h‖ + 4 ∑ ‖a k‖) + δ) d²` to the states `q j`, and
* for each wave `i`, the common force of all waves with the frequency of `i` does at most `(y (f i + 2 ‖h‖ + 4 ∑ ‖a k‖) + δ) d²` to them, and its reverse as well.

Here `pushed A q` is what `A` does to the state `q`, apart from a multiple of `q`, and the histories count with their chances `‖χ j‖ ^ 2`. The state of light and matter does not even have to be unchanging. It only has to be divided in this way. -/
theorem own_pushed (sp : Spaced f s γ) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) {δ : ℝ} (δ0 : 0 < δ) : ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ ε ≤ δ ∧ ∀ (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W) (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → Q),
    Inside E → (∀ v, Continuous fun t => R t v) → (∀ x, U 0 x = x) → (∀ B, Rate R (E B) (E (Complex.I • acts h B))) → Owned f R U E a N s Φ T ε χ w ρ q → ∀ y, Calm U E χ T y →
      ∑ j, ‖χ j‖ ^ 2 * ‖pushed h (q j)‖ ≤ (Module.finrank ℂ Q : ℝ) ^ 2 * (y * (2 * ‖h‖ + 4 * ∑ k ∈ s, ‖a k‖) + δ) ∧
      ∀ i ∈ s, ∑ j, ‖χ j‖ ^ 2 * ‖pushed (force a s f (f i) fun k => ρ j k * w j k) (q j)‖ ≤ (Module.finrank ℂ Q : ℝ) ^ 2 * (y * (f i + 2 * ‖h‖ + 4 * ∑ k ∈ s, ‖a k‖) + δ) ∧
        ∑ j, ‖χ j‖ ^ 2 * ‖pushed (adjoint (force a s f (f i) fun k => ρ j k * w j k)) (q j)‖ ≤ (Module.finrank ℂ Q : ℝ) ^ 2 * (y * (f i + 2 * ‖h‖ + 4 * ∑ k ∈ s, ‖a k‖) + δ) := by
  set G := ∑ k ∈ s, ‖a k‖ with hG
  have G0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have fpos : ∀ k ∈ s, 0 ≤ f k := fun k hk => (sp.pos.trans_le (sp.high k hk)).le
  have F0 : 0 ≤ ∑ k ∈ s, f k := Finset.sum_nonneg fpos
  have c0 : 0 ≤ 2 * ‖h‖ := by positivity
  obtain ⟨T, ε, T0, ε0, le, small⟩ := no_slack (κ := κ) (W := W) G0 zero_le_one c0 F0 sp.pos δ0
  refine ⟨T, ε, T0, ε0, le, fun E R U N Φ J _ χ w ρ q hE cont start rate own y calm => ?_⟩
  have hGE : ∑ k ∈ s, ‖E (a k)‖ ≤ G := Finset.sum_le_sum fun k _ => hE.small (a k)
  have y0 := calm_pos calm T0.le
  have sizeC : ∀ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 → ‖Complex.I • acts h B‖ ≤ 2 * ‖h‖ := fun B b1 => by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (acts_norm h B).trans ?_
    linarith [mul_le_mul_of_nonneg_left b1 (norm_nonneg h)]
  have few : ∀ (B : Q →L[ℂ] Q), ‖B‖ ≤ 1 → ∀ v, 0 ≤ v → ∀ t, 0 ≤ t → t ≤ T → stirred U (fun k => E (a k)) s χ (E B) (E (Complex.I • acts h B)) v t ≤ y * (v + (2 * ‖h‖ + 4 * (G * 1))) := fun B b1 v v0 t t0 tT => by
    refine (calm_stirred hE calm a s B (Complex.I • acts h B) v0 t0 tT).trans (mul_le_mul_of_nonneg_left ?_ y0)
    exact add_le_add (mul_le_of_le_one_right v0 b1) (load_le G0 le_rfl b1 (sizeC B b1))
  have light : ∀ i ∈ s, ∀ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 → ∑ j, ‖χ j‖ ^ 2 * ‖⟪q j, acts (force a s f (f i) fun k => ρ j k * w j k) B (q j)⟫_ℂ‖ ≤ y * (f i + 2 * ‖h‖ + 4 * G) + δ := fun i hi B b1 => by
    have l := own_light hE own cont start T0 ε0.le (rate B) sp hi fun t t0 tT => few B b1 (f i) (fpos i hi) t t0 tT
    have sl := small _ s _ _ (f i) hGE ((hE.small B).trans b1) ((hE.small _).trans (sizeC B b1)) (fpos i hi) (Finset.single_le_sum fpos hi)
    exact l.trans (by linarith)
  refine ⟨all_steps (fun _ => sq_nonneg _) own.unit (fun _ => h) fun B b1 => ?_, fun i hi => ⟨all_steps (fun _ => sq_nonneg _) own.unit _ (light i hi), all_steps (fun _ => sq_nonneg _) own.unit _ (both_ways _ (light i hi))⟩⟩
  have l := own_alone hE own cont start T0 ε0.le (rate B) sp fun t t0 tT => few B b1 0 le_rfl t t0 tT
  have sl := small _ s _ _ 0 hGE ((hE.small B).trans b1) ((hE.small _).trans (sizeC B b1)) le_rfl F0
  refine (Finset.sum_congr rfl fun j _ => ?_).trans_le (l.trans (by linarith))
  rw [ContinuousLinearMap.smul_apply, inner_smul_right, norm_mul, Complex.norm_I, one_mul]

end main

#print axioms force_le
#print axioms own_laws
#print axioms own_mean
#print axioms force_inside
#print axioms force_beside
#print axioms own_light
#print axioms own_alone
#print axioms all_steps
#print axioms both_ways
#print axioms own_pushed
end Nothingacts
