import Drivenbody

/- **Matter in given moving light changes at least as much as the light is strong.** The matter follows Schrödinger's equation with the force of classical waves, in several histories at once. If no quantity of the matter changes much in the time from `t₀ - x` to `t₀ + x`, then the energy does hardly anything to the states at the time `t₀` (`alone_small`), and the whole force does hardly anything either (`force_small`). The bounds depend on the sizes of the energy and of the coupling and on the highest and lowest frequency. They do not depend on the number of the waves and not on the distances between their frequencies. `body_bound` puts this together. -/
namespace Bodybound
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Inlight (Evolves drive)
open Standstill Samepitch Pushed Nothingacts Ratebound Stirring Drivenbody

section steps
variable {κ : Type*} {J : Type} [Fintype J] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {m : J → ℝ → Q ≃ₗᵢ[ℂ] Q} {h : Q →L[ℂ] Q} {a : κ → Q →L[ℂ] Q} {f : κ → ℝ} {s : Finset κ} {z : J → κ → ℂ} {p : J → ℝ} {q : J → Q} {B : Q →L[ℂ] Q} {A t₀ x y lo δ : ℝ}

/-- The whole force of the waves on the matter at the time `t`, in the history `j`. -/
noncomputable def forced (a : κ → Q →L[ℂ] Q) (f : κ → ℝ) (s : Finset κ) (z : J → κ → ℂ) (t : ℝ) (j : J) : Q →L[ℂ] Q := drive a (fun k => -f k) s (z j) t

/-- If hardly anything happens, the states at the time `t₀` would hardly change without the light. -/
theorem alone_small (d : Driven P m h a f s z p q A) (y0 : 0 ≤ y) (k : Quietly m p q t₀ x y) (b1 : ‖B‖ ≤ 1) (lo0 : 0 < lo) (low : ∀ k ∈ s, lo ≤ f k) (x1 : 1 ≤ x) (long : 2 * ((2 * ‖h‖ + 4 * A) / lo) ≤ δ * x) :
    ∑ j, p j * ‖mean (m j) (q j) (Complex.I • acts h B) t₀‖ ≤ (2 * ‖h‖ + 4 * A + 1) * y + δ := by
  have x0 : 0 < x := zero_lt_one.trans_le x1
  have r := after (X := y) (part_moves d B) (shares_small d) (Finset.mem_image.mpr ⟨none, Finset.none_mem_insertNone, rfl⟩) lo0 (speeds_low low) x0 ((part_change d k B (t := t₀ + x) (t' := t₀) (by linarith) le_rfl (by linarith) (by linarith)).trans (mul_le_of_le_one_left y0 b1)) (fun t h1 h2 => rates_change d y0 k b1 x0.le (by linarith) h2) (rates_size d b1 t₀)
  simp only [alone_rate lo0 low] at r
  have e : ∑ j, p j * ‖mean (m j) (q j) (Complex.I • acts h B) t₀‖ = ∑ j, ‖part m p q (Complex.I • acts h B) j t₀‖ := Finset.sum_congr rfl fun j _ => by rw [part, norm_mul, Complex.norm_real, Real.norm_of_nonneg (d.weight j)]
  have l : (y + 2 * ((2 * ‖h‖ + 4 * A) / lo)) / x ≤ y + δ := by
    rw [div_le_iff₀ x0]
    nlinarith
  rw [e]
  linarith

/-- If hardly anything happens, the whole force does hardly anything to the states at the time `t₀`. -/
theorem force_small (d : Driven P m h a f s z p q A) {R Y : ℝ} (whole : ∑ j, ‖rate (all s) (fun j b => part m p q (pushes a B (Complex.I • acts h B) b) j) (fun j => shares (z j)) (speeds f) j t₀‖ ≤ R) (alone : ∑ j, p j * ‖mean (m j) (q j) (Complex.I • acts h B) t₀‖ ≤ Y) :
    ∑ j, p j * ‖mean (m j) (q j) (acts (forced a f s z t₀ j) B) t₀‖ ≤ R + Y := by
  refine le_trans ?_ (add_le_add whole alone)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [whole_rate, part]
  have e : p j * ‖mean (m j) (q j) (acts (forced a f s z t₀ j) B) t₀‖ = ‖(p j : ℂ) * (Complex.I * mean (m j) (q j) (acts (drive a (fun k => -f k) s (z j) t₀) B) t₀)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (d.weight j), forced]
  have e' : p j * ‖mean (m j) (q j) (Complex.I • acts h B) t₀‖ = ‖(p j : ℂ) * mean (m j) (q j) (Complex.I • acts h B) t₀‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (d.weight j)]
  rw [e, e']
  refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
  rw [add_sub_cancel_left]

omit [Fintype J] in
/-- The whole force is one of the forces `D`. -/
theorem forced_in {D : Submodule ℝ (Q →L[ℂ] Q)} (inD : ∀ k ∈ s, ∀ z : ℂ, z • a k + adjoint (z • a k) ∈ D) (t : ℝ) (j : J) : forced a f s z t j ∈ D := D.sum_mem fun k hk => inD k hk _

theorem forced_size (d : Driven P m h a f s z p q A) (t : ℝ) (j : J) : ‖forced a f s z t j‖ ≤ 2 * A := by
  refine (Truelight.drive_le a _ s (d.small j) t).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left d.coupling zero_le_two

omit [CompleteSpace Q] in
theorem quietly_pos (x0 : 0 ≤ x) (k : Quietly m p q t₀ x y) : 0 ≤ y := by
  have := k 0 (by rw [norm_zero]; exact zero_le_one) t₀ t₀ (by linarith) (by linarith) (by linarith) (by linarith)
  simpa using this

end steps

/-- The numbers in `body_bound`. -/
theorem numbers {c₀ K H E S Y₁ Y₂ y δ : ℝ} (K0 : 0 ≤ K) (H0 : 0 < H) (E1 : 1 ≤ E) (δ0 : 0 < δ) (one : Y₁ ≤ (K + 1) * y + δ) (two : Y₂ ≤ 20 * H * y + 30 * (K * y) + δ * K + ((K + 1) * y + δ)) (k : c₀ * S ≤ E * (Y₁ + Y₂)) : c₀ / (E * (20 * H + 32 * K + 2)) * S ≤ y + δ := by
  have L0 : 0 < 20 * H + 32 * K + 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine k.trans ?_
  have : Y₁ + Y₂ ≤ (y + δ) * (20 * H + 32 * K + 2) := by nlinarith [mul_nonneg δ0.le K0, mul_pos δ0 H0]
  calc E * (Y₁ + Y₂) ≤ E * ((y + δ) * (20 * H + 32 * K + 2)) := mul_le_mul_of_nonneg_left this (by linarith)
    _ = _ := by ring

/-- **Matter in given moving light changes at least as much as the light is strong.** `D` is a set of forces, and the matter answers to it (`Stirring.Answer`). `A` is a bound for the whole coupling of the matter to the waves, and `H` is a bound for their frequencies. Then there is a number `c > 0` that depends only on these. For every lowest frequency `lo` and every error `δ` there is a time `x` with the following property. Take any finite set of waves with frequencies between `lo` and `H`, any amplitudes and phases, and any histories with any weights. If every quantity of the matter with a size of at most one changes by at most `y` in the time from `t₀ - x` to `t₀ + x`, added up over the histories, then `c` times the strength of the light at the time `t₀` is at most `y + δ`. The strength is the mean of `‖X q‖ ^ 2`, where `X` is the whole force and `q` is the state of the matter, both at the time `t₀`. -/
theorem body_bound {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [FiniteDimensional ℂ Q] {h : Q →L[ℂ] Q} {D : Submodule ℝ (Q →L[ℂ] Q)} {A H c₀ e : ℝ} (A0 : 0 ≤ A) (H0 : 0 < H) (c0 : 0 < c₀) (e0 : 0 ≤ e) (ans : Answer h D (2 * A) c₀ e) :
    ∃ c : ℝ, 0 < c ∧ ∀ lo δ : ℝ, 0 < lo → 0 < δ → ∃ x : ℝ, 0 < x ∧ ∀ {κ : Type*} {J : Type} [Fintype J] {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {m : J → ℝ → Q ≃ₗᵢ[ℂ] Q} {a : κ → Q →L[ℂ] Q} {f : κ → ℝ} {s : Finset κ} {z : J → κ → ℂ} {p : J → ℝ} {q : J → Q},
      Driven P m h a f s z p q A → (∀ k ∈ s, lo ≤ f k) → (∀ k ∈ s, f k ≤ H) → (∀ k ∈ s, ∀ z : ℂ, z • a k + adjoint (z • a k) ∈ D) → ∀ t₀ y : ℝ, Quietly m p q t₀ x y →
        c * (∑ j, p j * ‖forced a f s z t₀ j (m j t₀ (q j))‖ ^ 2 - e) ≤ y + δ := by
  set K := 2 * ‖h‖ + 4 * A with hK
  have K0 : 0 ≤ K := by positivity
  set E := (Module.finrank ℂ Q : ℝ) ^ 2 + 1 with hE
  have E1 : 1 ≤ E := by have := sq_nonneg (Module.finrank ℂ Q : ℝ); linarith
  refine ⟨c₀ / (E * (20 * H + 32 * K + 2)), by positivity, fun lo δ lo0 δ0 => ?_⟩
  obtain ⟨x₁, x₁0, near⟩ := now H0 δ0
  refine ⟨max x₁ (max 1 (2 * (K / lo) / δ)), lt_max_of_lt_left x₁0, fun {κ J _ P m a f s z p q} d low high inD t₀ y k => ?_⟩
  set x := max x₁ (max 1 (2 * (K / lo) / δ)) with hx
  have x1 : 1 ≤ x := (le_max_left _ _).trans (le_max_right _ _)
  have x0 : 0 ≤ x := zero_le_one.trans x1
  have long : 2 * (K / lo) ≤ δ * x := by
    have := (le_max_right 1 (2 * (K / lo) / δ)).trans (le_max_right x₁ _)
    rw [div_le_iff₀ δ0] at this
    linarith
  have y0 := quietly_pos x0 k
  have k₁ := quietly_less k (le_max_left x₁ (max 1 (2 * (K / lo) / δ)))
  have one : ∀ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 → ∑ j, p j * ‖mean (m j) (q j) (Complex.I • acts h B) t₀‖ ≤ (K + 1) * y + δ := fun B b1 => alone_small d y0 k b1 lo0 low x1 long
  have two : ∀ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 → ∑ j, p j * ‖mean (m j) (q j) (acts (forced a f s z t₀ j) B) t₀‖ ≤ 20 * H * y + 30 * (K * y) + δ * K + ((K + 1) * y + δ) := fun B b1 =>
    force_small d (near (part_moves d B) (shares_small d) (speeds_high H0.le (fun i hi => lo0.le.trans (low i hi)) high) (fun t t' h1 h2 h3 h4 => (part_change d k₁ B h1 h2 h3 h4).trans (mul_le_of_le_one_left y0 b1)) (fun t h1 h2 => rates_change d y0 k₁ b1 x₁0.le h1 h2) (rates_size d b1 t₀)) (one B b1)
  have one' : ∀ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 → ∑ j, p j * ‖mean (m j) (q j) (acts h B) t₀‖ ≤ (K + 1) * y + δ := fun B b1 => by
    refine (Finset.sum_congr rfl fun j _ => ?_).trans_le (one B b1)
    rw [mean_smul, norm_mul, Complex.norm_I, one_mul]
  have P1 := steps_at d (fun _ => h) one'
  have P2 := steps_at d (forced a f s z t₀) two
  have unit : ∀ j, ‖m j t₀ (q j)‖ = 1 := fun j => ((m j t₀).norm_map _).trans (d.unit j)
  have each : ∀ j, p j * (c₀ * (‖forced a f s z t₀ j (m j t₀ (q j))‖ ^ 2 - e)) ≤ p j * ‖pushed h (m j t₀ (q j))‖ + p j * ‖pushed (forced a f s z t₀ j) (m j t₀ (q j))‖ := fun j => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ans _ (unit j) _ (forced_in inD t₀ j) (forced_size d t₀ j)) (d.weight j)
  have total := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => each j
  rw [Finset.sum_add_distrib] at total
  have Y10 : 0 ≤ (K + 1) * y + δ := by positivity
  have Y20 : 0 ≤ 20 * H * y + 30 * (K * y) + δ * K + ((K + 1) * y + δ) := by positivity
  refine numbers (Y₁ := (K + 1) * y + δ) (Y₂ := 20 * H * y + 30 * (K * y) + δ * K + ((K + 1) * y + δ)) K0 H0 E1 δ0 le_rfl le_rfl ?_
  have less : c₀ * (∑ j, p j * ‖forced a f s z t₀ j (m j t₀ (q j))‖ ^ 2 - e) ≤ ∑ j, p j * (c₀ * (‖forced a f s z t₀ j (m j t₀ (q j))‖ ^ 2 - e)) := by
    have r : ∑ j, p j * (c₀ * (‖forced a f s z t₀ j (m j t₀ (q j))‖ ^ 2 - e)) = c₀ * (∑ j, p j * ‖forced a f s z t₀ j (m j t₀ (q j))‖ ^ 2 - (∑ j, p j) * e) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [r]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_of_le_one_left e0 d.weights) _) c0.le
  refine less.trans (total.trans ((add_le_add P1 P2).trans ?_))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg Y10 Y20)

#print axioms alone_small
#print axioms force_small
#print axioms forced_in
#print axioms forced_size
#print axioms quietly_pos
#print axioms numbers
#print axioms body_bound
end Bodybound
