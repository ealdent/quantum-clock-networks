import Allthrough

/- **Every state of a universe like ours, with one size, contains time.**

The universe has one size `exp a`. It contains the energy of empty space, light, matter at rest, and `n` fields `f` with any energies: `U f` in each volume and `Q f` in the differences from place to place (`ours`). Space can be flat or curved. The fields can act on each other in any smooth way. They can be the values of ordinary fields on a lattice. They can also be the amplitudes of waves of gravity, or the two numbers that say how unevenly space is stretched, because these enter the equation in the same form. There can be any other matter with an energy `h a` that may change with the size. `Λ` is the least value of `U`.

**What is proved.** Let `Λ` be positive. If space has positive curvature, take only sizes from which on the energy of empty space is larger than what the curvature takes away. Then the potential is positive and changes slowly with the size (`ours_positive`). So the theorem of `Allthrough` holds: nearly all of every state that is not mainly at large fields at one size, with bounded momenta there, comes from starts that tell the time of clocks at rest until the universe leaves a given range of sizes (`time_in_every_state`). Along each of these histories Friedmann's equation holds with all its terms: the motion of the fields, `U`, the curvature, matter and light (`friedmann_ours`).

**What this does not show.** All that is said in `Allthrough` holds here too. There is one size for all places. The number of fields is finite. Waves of gravity are weak here: to higher orders they act on each other and on the fields with terms that are not of this form. The order of the factors in the equation is the one without first slopes. If the curvature is positive, the small sizes near the turning point are left out; there the potential can be negative and states can grow. -/
namespace Likeours
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Manystarts Manytones Mostof Mostgood Everyfield Fieldhistories Allthrough

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The values of all fields. -/
def fields (q : Fin (n + 1) → ℝ) : Fin n → ℝ := fun x => q x.succ

/-- **The potential of a universe like ours** with the size `exp a`. The fields have the energy `U f` in each volume, with the energy of empty space in it, and the energy `Q f` in their differences from place to place. Matter at rest has the amount `D`, light the amount `L`, and `k` is the curvature of space. -/
noncomputable def ours (U Q : (Fin n → ℝ) → ℝ) (D L k : ℝ) (q : Fin (n + 1) → ℝ) : ℝ :=
  Real.exp (6 * q 0) * U (fields q) + Real.exp (4 * q 0) * (Q (fields q) - k) + Real.exp (3 * q 0) * D + Real.exp (2 * q 0) * L

theorem fields_smooth {m : ℕ} : ContDiff ℝ m (fields (n := n)) := contDiff_pi.mpr fun x => contDiff_apply ℝ ℝ x.succ

theorem ours_smooth {U Q : (Fin n → ℝ) → ℝ} {m : ℕ} (sU : ContDiff ℝ m U) (sQ : ContDiff ℝ m Q) (D L k : ℝ) : ContDiff ℝ m (ours U Q D L k) := by
  have c : ContDiff ℝ m fun q : Fin (n + 1) → ℝ => q 0 := contDiff_apply ℝ ℝ 0
  have e : ∀ r : ℝ, ContDiff ℝ m fun q : Fin (n + 1) → ℝ => Real.exp (r * q 0) := fun r => Real.contDiff_exp.comp (contDiff_const.mul c)
  exact ((((e 6).mul (sU.comp fields_smooth)).add ((e 4).mul ((sQ.comp fields_smooth).sub contDiff_const))).add ((e 3).mul contDiff_const)).add ((e 2).mul contDiff_const)

/-- The slope of this potential in the size. -/
theorem ours_rate {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ 1 U) (sQ : ContDiff ℝ 1 Q) (D L k : ℝ) (q : Fin (n + 1) → ℝ) :
    hill (ours U Q D L k) q 0 = 6 * (Real.exp (6 * q 0) * U (fields q)) + 4 * (Real.exp (4 * q 0) * (Q (fields q) - k)) + 3 * (Real.exp (3 * q 0) * D) + 2 * (Real.exp (2 * q 0) * L) := by
  refine hill_line (((ours_smooth (m := 1) sU sQ D L k).differentiable (by norm_num)) q) ?_
  have same : ∀ t : ℝ, fields (q + t • along 0) = fields q := fun t => by
    funext x
    simp [fields, along, Fin.succ_ne_zero]
  have size : ∀ t : ℝ, (q + t • along (0 : Fin (n + 1))) 0 = q 0 + t := fun t => by simp [along]
  have e : (fun t : ℝ => ours U Q D L k (q + t • along 0)) = fun t => Real.exp (6 * (q 0 + t)) * U (fields q) + Real.exp (4 * (q 0 + t)) * (Q (fields q) - k) + Real.exp (3 * (q 0 + t)) * D + Real.exp (2 * (q 0 + t)) * L := by
    funext t
    rw [ours, same, size]
  rw [e]
  have d : ∀ r : ℝ, HasDerivAt (fun t : ℝ => Real.exp (r * (q 0 + t))) (r * Real.exp (r * q 0)) 0 := fun r => by
    have := (((hasDerivAt_id (0 : ℝ)).const_add (q 0)).const_mul r).exp
    simpa [mul_comm] using this
  refine ((((d 6).mul_const _).add ((d 4).mul_const _)).add ((d 3).mul_const _)).add ((d 2).mul_const _) |>.congr_deriv ?_
  ring

/-- **The one condition on the amounts**: at the size `α` the energy of empty space is larger than what the curvature takes away. For a flat space or one with negative curvature this is true at every size. Then the potential is positive for all larger sizes, and it changes with the size at most at a fixed rate. -/
theorem ours_positive {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ 1 U) (sQ : ContDiff ℝ 1 Q) {Λ D L k α β : ℝ} (U0 : ∀ f, Λ ≤ U f) (Q0 : ∀ f, 0 ≤ Q f) (D0 : 0 ≤ D) (L0 : 0 ≤ L) (Λ0 : 0 < Λ) (bend : k < Real.exp (2 * α) * Λ) :
    0 < Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k) ∧ (∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc α β → Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k) ≤ ours U Q D L k q) ∧
      ∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc α β → |hill (ours U Q D L k) q 0| ≤ (6 + 10 * |k| / (Real.exp (2 * α) * Λ - k)) * ours U Q D L k q := by
  obtain ⟨g, hg⟩ : ∃ g, g = Real.exp (2 * α) * Λ - k := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; linarith
  have low : ∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc α β → Real.exp (4 * q 0) * g ≤ ours U Q D L k q := fun q hq => by
    have a : Real.exp (6 * q 0) = Real.exp (4 * q 0) * Real.exp (2 * q 0) := by rw [← Real.exp_add]; congr 1; ring
    have b : Real.exp (2 * α) * Λ ≤ Real.exp (2 * q 0) * U (fields q) := mul_le_mul (Real.exp_le_exp.mpr (by linarith [hq.1])) (U0 _) Λ0.le (Real.exp_pos _).le
    have c : Real.exp (4 * q 0) * (Real.exp (2 * α) * Λ) ≤ Real.exp (4 * q 0) * (Real.exp (2 * q 0) * U (fields q)) := mul_le_mul_of_nonneg_left b (Real.exp_pos _).le
    have d : 0 ≤ Real.exp (4 * q 0) * Q (fields q) := mul_nonneg (Real.exp_pos _).le (Q0 _)
    have e : 0 ≤ Real.exp (3 * q 0) * D := by positivity
    have f : 0 ≤ Real.exp (2 * q 0) * L := by positivity
    rw [ours, a, hg]
    linarith
  rw [← hg]
  refine ⟨by positivity, fun q hq => (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hq.1])) g0.le).trans (low q hq), fun q hq => ?_⟩
  have l := low q hq
  have x : Real.exp (4 * q 0) * |k| * 10 ≤ 10 * |k| / g * ours U Q D L k q := by
    have := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 10 * |k| / g)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have u : 0 ≤ Real.exp (6 * q 0) * U (fields q) := mul_nonneg (Real.exp_pos _).le (Λ0.le.trans (U0 _))
  have d : 0 ≤ Real.exp (4 * q 0) * Q (fields q) := mul_nonneg (Real.exp_pos _).le (Q0 _)
  have e : 0 ≤ Real.exp (3 * q 0) * D := by positivity
  have f : 0 ≤ Real.exp (2 * q 0) * L := by positivity
  have k₁ : Real.exp (4 * q 0) * k ≤ Real.exp (4 * q 0) * |k| := mul_le_mul_of_nonneg_left (le_abs_self k) (Real.exp_pos _).le
  have k₂ : -(Real.exp (4 * q 0) * |k|) ≤ Real.exp (4 * q 0) * k := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le k) (Real.exp_pos (4 * q 0)).le
    linarith
  have k₃ : 0 ≤ Real.exp (4 * q 0) * |k| := by positivity
  rw [ours_rate sU sQ, add_mul]
  refine abs_le.mpr ⟨?_, ?_⟩
  · refine le_trans (neg_le_neg (add_le_add le_rfl x)) ?_
    rw [ours]
    linarith
  · refine le_trans ?_ (add_le_add le_rfl x)
    rw [ours]
    linarith

/-- **Every state of a universe like ours, with one size, contains time.** Space can be flat or curved. The universe contains the energy of empty space, light, matter at rest, and a field at each of `n` places with any energies `U` and `Q`. The variables `q x.succ` can also be waves of gravity or the numbers that say how unevenly space is stretched. It contains any other matter with the energy `h a`. If space is curved, only sizes are taken for which the energy of empty space is larger than what the curvature takes away. The state obeys the equation without time. At one size it is not mainly at large fields, and its momenta are bounded (`Fieldwide.Bounded`). Then nearly all of what it says comes from starts that tell the time of clocks at rest until the universe leaves the range of sizes. Their histories last at least for the time `t₀`, which does not depend on the step. -/
theorem time_in_every_state [CompleteSpace W] {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) U) (sQ : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) Q) {Λ D L k : ℝ} (U0 : ∀ f, Λ ≤ U f) (Q0 : ∀ f, 0 ≤ Q f) (D0 : 0 ≤ D) (L0 : 0 ≤ L) (Λ0 : 0 < Λ)
    {h : ℝ → W →L[ℂ] W} (sh : ContDiff ℝ (2 * (n + 1) + 1 : ℕ) h) (self : ∀ a u v, ⟪h a u, v⟫_ℂ = ⟪u, h a v⟫_ℂ)
    {α α₁ α₂ β₂ β₁ β a₀ R₀ R₁ r : ℝ} (bend : k < Real.exp (2 * α) * Λ) (P Θ : ℝ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (w : α₂ < β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hR : √n * (R₀ + 2 * (β - α) + 5) + (β - α) + 1 ≤ R₁)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k) → 0 < ε → ∃ t₀, 0 < t₀ ∧ ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂,
      Solves univ K metric 0 0 0 0 (ours U Q D L k) (content h) Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ → ∀ s₀ k₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ Lives (ours U Q D L k) h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Lives (ours U Q D L k) h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  obtain ⟨v0, low, rate⟩ := ours_positive (β := β) (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) U0 Q0 D0 L0 Λ0 bend
  exact every_state_at_rest (ours_smooth sU sQ D L k) sh self v0 low rate P Θ a₁ a₂ w b₂ b₁ h₀ R0 hr hR even₀ wide

/-- **Friedmann's equation in this universe.** Along each history the square of the rate at which space grows is the energy of the motion of the fields, and `U`, and `(Q - k) / size²`, and matter like `1 / size³`, and light like `1 / size⁴`, as in relativity. If Hamilton's rule is broken at the start, what it is broken by acts like a small amount `d` of matter at rest, positive or negative, that never changes. -/
theorem friedmann_ours {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (3 : ℕ) U) (sQ : ContDiff ℝ (3 : ℕ) Q) (D L k : ℝ) {h : ℝ → W →L[ℂ] W} (sh : ContDiff ℝ (1 : ℕ) h) {T : ℝ} {q p : ℝ → Fin (n + 1) → ℝ} (y : Motion (timed (ours U Q D L k) (content h) proper) T q p) : ∃ d : ℝ, d = -(Real.exp (-(3 * q 0 0)) * (-(p 0 0) ^ 2 + ∑ x : Fin n, p 0 x.succ ^ 2 + ours U Q D L k (q 0))) ∧
    ∀ s ∈ Icc 0 T, ∃ v, HasDerivAt (fun s => q s 0) v s ∧ v ^ 2 = Real.exp (-(6 * q s 0)) * ∑ x : Fin n, p s x.succ ^ 2 + U (fields (q s)) + Real.exp (-(2 * q s 0)) * (Q (fields (q s)) - k) + Real.exp (-(3 * q s 0)) * (D + d) + Real.exp (-(4 * q s 0)) * L := by
  refine ⟨_, rfl, fun s hs => ?_⟩
  obtain ⟨a, b⟩ := friedmann (m := 0) (ours_smooth sU sQ D L k) (content_smooth sh) proper_smooth y hs
  refine ⟨_, a, ?_⟩
  obtain ⟨H, hH⟩ : ∃ H, H = Real.exp (-(3 * q 0 0)) * (-(p 0 0) ^ 2 + ∑ x : Fin n, p 0 x.succ ^ 2 + ours U Q D L k (q 0)) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-q s 0) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; exact Real.exp_pos _
  have x : ∀ m : ℕ, Real.exp (-(m * q s 0)) = e ^ m := fun m => by rw [he, ← Real.exp_nat_mul]; congr 1; ring
  have x' : ∀ m : ℕ, Real.exp (m * q s 0) = (e ^ m)⁻¹ := fun m => by rw [← x, Real.exp_neg, inv_inv]
  have x2 := x 2
  have x3 := x 3
  have x4 := x 4
  have x6 := x 6
  have y2 := x' 2
  have y3 := x' 3
  have y4 := x' 4
  have y6 := x' 6
  push_cast at x2 x3 x4 x6 y2 y3 y4 y6
  simp only [proper] at b ⊢
  rw [← hH, ours, x3, y2, y3, y4, y6] at b
  rw [← hH, x2, x3, x4, x6]
  have p2 : (p s 0) ^ 2 = ∑ x : Fin n, p s x.succ ^ 2 + ((e ^ 6)⁻¹ * U (fields (q s)) + (e ^ 4)⁻¹ * (Q (fields (q s)) - k) + (e ^ 3)⁻¹ * D + (e ^ 2)⁻¹ * L) - (e ^ 3)⁻¹ * H := by
    rw [← b]
    field_simp
    ring
  have sq : (-(e ^ 3 * p s 0)) ^ 2 = e ^ 6 * (p s 0) ^ 2 := by ring
  rw [sq, p2]
  field_simp
  ring

#print axioms fields_smooth
#print axioms ours_smooth
#print axioms ours_rate
#print axioms ours_positive
#print axioms time_in_every_state
#print axioms friedmann_ours
end Likeours
