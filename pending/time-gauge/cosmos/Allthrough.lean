import Fieldway
import Fieldhistories
import Fieldwide

/- **Time in every state of a universe with one size and fields that act on each other.**

The universe has one size `exp a` for all places and a field at each of `n` places. The places act on each other through any smooth positive potential `V`. It contains any matter, whose energy `E` can depend on the size and on the fields. A state obeys the equation without time, `K⁻² (-Ψ_aa + ∑ Ψ_xx) = V Ψ + 2 K⁻¹ E Ψ`. `K` is large if the energies are far below the Planck energy.

**What is proved.** Nearly all of EVERY such state consists of starts that tell time all the way through a range of sizes (`every_state`). The starts are counted for sizes from `α₂` to `β₂`, and their histories are followed in the larger range from `α₁` to `β₁`. For each of these starts there is a history of the universe that obeys Hamilton's equations. It goes on until the size comes to an end of the larger range and moves out of it. This takes at least a time `t₀ > 0` that is the same for all good starts, and it depends neither on the step `τ` nor on `K` or the state (`long`). What the state says through the packet along this history obeys Schrödinger's equation with the energy of the content, up to less than one step `τ` before the end (`Throughout`). The step and the error can be as small as one likes. The starts that fail have together at most the share `ε` of the weight of the good ones, and the good ones have at least a fixed part of the state.

The only condition on the state is on ONE size `a₀` and on a bounded set of fields: there it is not mainly at the large fields of this set, and its momenta are bounded (`Fieldwide.Bounded`). `Anystart` shows that every smooth start meets it. No history is given, and nothing is asked about packets, about the sign of the speed or about the state at other sizes: that the state does not get out of hand follows from the equation (`Fieldwide.wide`), and that no history stops inside the range too (`Fieldhistories.reaches`).

In relativity with a flat space, a positive energy `Λ` of empty space and a field on any lattice with any mass all conditions on `V` and `E` are true for any range of sizes, and with the right lapse the time is the one of clocks at rest (`every_state_of_relativity`, `Lives`).

**What this does not show.** One size for all places is an approximation: the fields do not change the shape of space from place to place. The number of places is finite, and nothing is said about finer and finer lattices. The energy of the content is a bounded operator. Weight is the square of what the state says through a packet; it depends on the variables that are used, and it is not shown that it is a probability. The starts are on a grid and overlap. How large `K` has to be is not computed; it depends on the range, on `ε`, `η`, `τ`, and on the number of places. Both directions appear, space that grows and space that shrinks, and nothing prefers one of them. Each start has a history and a time of its own, and nothing chooses one of them. That there are such states, one for each smooth start, is shown in `Fieldexists`. -/
namespace Allthrough
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Manystarts Manytones Familypackets Mostof Mostgood Mostgravity Everyfield Wholeway Fieldway Fieldhistories

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **A start that tells time all the way.** From the start `z` there is a history for a time `t`, whose sizes stay between `α₁` and `β₁`. At the end it goes out of this range: at the size `α₁` while space shrinks, or at the size `β₁` while space grows. The history lasts at least for the time `t₀`. And the start tells time along this history for a whole number of steps `τ`, up to less than one step before the end. -/
def Throughout (V : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (N : (Fin (n + 1) → ℝ) → ℝ) (α β α₁ β₁ t₀ : ℝ) (k₀ : Set (Fin (n + 1) → ℝ)) (M₀ : Fin (n + 1) → Fin (n + 1) → ℂ) (δ τ R η : ℝ)
    (q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ) (A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ) (K : ℝ) (Ψ : (Fin (n + 1) → ℝ) → W) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : Prop :=
  ∃ t q' p', Motion (timed V E N) t q' p' ∧ q' 0 = z.1 ∧ p' 0 = z.2 ∧ (∀ s ∈ Icc 0 t, q' s 0 ∈ Icc α₁ β₁) ∧ (q' t 0 = α₁ ∧ 0 < p' t 0 ∨ q' t 0 = β₁ ∧ p' t 0 < 0) ∧ t₀ ≤ t ∧
    ∃ j : ℕ, j * τ ≤ t ∧ t < (j + 1) * τ ∧ Tells V E N α β k₀ M₀ δ (j * τ) R η (q j) (p j) (M j) (c j) (A j) K Ψ z ∧ ∀ s ∈ Icc 0 (j * τ), q j z s = q' s

/-- **A history that begins well inside the range of sizes needs a time to come to an end of it.** The momenta are at most `b`, so the size changes at most with the speed `C₂ N b`. -/
theorem long {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {α₁ α₂ β₂ β₁ v C₁ C₂ b : ℝ} (tame : Tame V N α₁ β₁ v C₁ C₂) (C0 : 0 < C₂) (b0 : 0 < b)
    {t : ℝ} (t0 : 0 ≤ t) {q p : ℝ → Fin (n + 1) → ℝ} (y : Motion (timed V E N) t q p) (stays : ∀ s ∈ Icc 0 t, q s 0 ∈ Icc α₁ β₁ ∧ ‖p s‖ ≤ b) {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (q0 : q 0 = z.1) (leaves : q t 0 = α₁ ∧ 0 < p t 0 ∨ q t 0 = β₁ ∧ p t 0 < 0) :
    z.1 0 ∈ Icc α₂ β₂ → min (α₂ - α₁) (β₁ - β₂) / (C₂ * N (fun _ => α₁) * b) ≤ t := fun hz => by
  have h0 := (stays 0 ⟨le_rfl, t0⟩).1
  have n0 : 0 < N fun _ => α₁ := tame.pos _ ⟨le_rfl, h0.1.trans h0.2⟩
  have slow := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => q s 0) (C := C₂ * N (fun _ => α₁) * b) (a := 0) (b := t) (fun s hs => (friedmann sV sE sN y hs).1.hasDerivWithinAt) (fun s hs => by
    obtain ⟨i, u⟩ := stays s (Ico_subset_Icc_self hs)
    have f : N (q s) ≤ C₂ * N fun _ => α₁ := tame.pace _ _ i ⟨le_rfl, i.1.trans i.2⟩
    have g : |p s 0| ≤ b := (norm_le_pi_norm (p s) 0).trans u
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (tame.pos _ i)]
    exact mul_le_mul f g (abs_nonneg _) (by positivity)) t ⟨t0, le_rfl⟩
  simp only [Real.norm_eq_abs, sub_zero, q0] at slow
  rw [div_le_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ slow
  rcases leaves with e | e <;> rw [e.1]
  · exact (min_le_left _ _).trans ((by linarith [hz.1] : α₂ - α₁ ≤ -(α₁ - z.1 0)).trans (neg_le_abs _))
  · exact (min_le_right _ _).trans ((by linarith [hz.2] : β₁ - β₂ ≤ β₁ - z.1 0).trans (le_abs_self _))

/-- **Nearly all of each state tells time all the way** from one end of a range of sizes to the other, or to the same end for the starts for which space shrinks first. -/
theorem all_way [CompleteSpace W] {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (many : 3 * (n + 1) ≤ 2 * m) (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) (self : ∀ q u v, ⟪E q u, v⟫_ℂ = ⟪u, E q v⟫_ℂ)
    {α α₁ α₂ α₃ β₃ β₂ β₁ β r r₂ L Kₑ v C₁ C₂ : ℝ} (a₁ : α < α₁) (a₂ : α₁ < α₂) (a₃ : α₂ < α₃) (b₃ : β₃ < β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (w : α₃ ≤ β₃) (rr : r + 1 + (β₁ - α₁) + 1 < r₂) (tame : Tame V N α₁ β₁ v C₁ C₂) (v0 : 0 < v) (L0 : 0 ≤ L) {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j)
    (State : ℝ → ((Fin (n + 1) → ℝ) → W) → (Fin (n + 1) → (Fin (n + 1) → ℝ) → W) → (Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) → Prop)
    (solves : ∀ K Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → Solves univ K metric (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) V E Ψ Ψ₁ Ψ₂)
    (near : ∀ K, Kₑ ≤ K → ∀ Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → ∫ q in box α β r₂, (‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) ≤ L * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → C₂ * δ < v → 0 < ε → ∃ t₀, 0 < t₀ ∧ ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → ∀ a₀ b₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, Throughout V E N α β α₁ β₁ t₀ (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ (start K R a₀ b₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K a₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Throughout V E N α β α₁ β₁ t₀ (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ (start K R a₀ b₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) := by
  have αβ : α₁ ≤ β₁ := by linarith
  obtain ⟨R, c₀, R0, c0, h⟩ := follow (r' := r + 1 + (β₁ - α₁) + 1) many sV sE sN self a₁ a₂.le a₃ b₃ b₂.le b₁ (by linarith) rr L0 even₀ wide State solves near
  refine ⟨R, c₀, R0, c0, fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨C0, l0⟩ := least_pos αβ tame few
  obtain ⟨ρ, ρ0, h⟩ := h δ ε δ0 ε0
  obtain ⟨b, hb⟩ : ∃ b, b = most α₁ β₁ v C₁ C₂ ρ δ + 1 := ⟨_, rfl⟩
  have b0 : 0 < b := by
    have : 0 ≤ most α₁ β₁ v C₁ C₂ ρ δ := mul_nonneg ρ0.le (Real.exp_pos _).le
    linarith
  have n0 : 0 < N fun _ => α₁ := tame.pos _ ⟨le_rfl, αβ⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = min (α₂ - α₁) (β₁ - β₂) / (C₂ * N (fun _ => α₁) * b) := ⟨_, rfl⟩
  refine ⟨t₀, by rw [ht₀]; exact div_pos (lt_min (by linarith) (by linarith)) (by positivity), fun τ τ0 => ?_⟩
  obtain ⟨J, hJ⟩ := exists_nat_gt ((β₁ - α₁) / least N α₁ v C₂ δ / τ)
  rw [div_lt_iff₀ τ0] at hJ
  obtain ⟨q, p, M, c, A, h⟩ := h J (fun j => j * τ) (max ρ b) (by simp) (fun j => by positivity) (le_max_left _ _)
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h η η0
  refine ⟨K₀, K1, fun K hK Ψ Ψ₁ Ψ₂ st a₀ b₀ => ?_⟩
  obtain ⟨G, hG, sum, rest⟩ := h K hK Ψ Ψ₁ Ψ₂ st a₀ b₀
  have is : ∀ z, Follows V E N α β (box α₂ β₂ (r + 1)) (box α₁ β₁ (r + 1 + (β₁ - α₁) + 1)) M₀ ρ δ (max ρ b) R η J (fun j => j * τ) q p M c A K Ψ z → Throughout V E N α β α₁ β₁ t₀ (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ z := fun z ⟨near, j, hj, tells, lasts, top⟩ => by
    obtain ⟨t, t0, t1, q', p', y, q0, p0, stays, leaves⟩ := reaches sV sE sN tame v0 few ρ0.le (z := z) ⟨⟨⟨a₂.le.trans tells.place.1.1, tells.place.1.2.trans b₂.le⟩, tells.place.2⟩, near, tells.rule⟩
    obtain ⟨q₂, p₂, y₂, q₂0, p₂0, stays₂⟩ := lasts
    have le : j * τ ≤ t := last sV sE sN tame.pos t0 y leaves y₂ (by rw [q₂0, q0]) (by rw [p₂0, p0]) fun s hs => (stays₂ s hs).1.1
    have jJ : j < J := by
      refine lt_of_le_of_ne hj fun e => ?_
      rw [e] at le
      linarith
    have lt : t < (j + 1) * τ := by
      by_contra no
      push_neg at no
      refine top jJ ⟨q', p', ⟨fun s hs => y.goes s ⟨hs.1, hs.2.trans ?_⟩, fun s hs => y.pushed s ⟨hs.1, hs.2.trans ?_⟩⟩, q0, p0, fun s hs => ?_⟩
      · push_cast; exact no
      · push_cast; exact no
      · obtain ⟨a, a'⟩ := stays s ⟨hs.1, hs.2.trans (by push_cast; exact no)⟩
        exact ⟨a, a'.trans (by rw [← hb]; exact le_max_right _ _)⟩
    have o : (timed V E N).Smooth m := total_smooth fun _ => times_smooth (law_smooth sV sE) sN
    refine ⟨t, q', p', y, q0, p0, fun s hs => (stays s hs).1.1, leaves, ht₀.le.trans (long sV sE sN tame C0 b0 t0 y (fun s hs => ⟨(stays s hs).1.1, (stays s hs).2.trans hb.ge⟩) q0 leaves tells.place.1), j, le, lt, tells, fun s hs => ?_⟩
    exact (motion_one o tells.history ⟨fun s hs => y.goes s ⟨hs.1, hs.2.trans le⟩, fun s hs => y.pushed s ⟨hs.1, hs.2.trans le⟩⟩ (by rw [tells.start.1, q0]) (by rw [tells.start.2, p0]) s hs).1
  exact ⟨G, fun x hx => is _ (hG x hx), sum, fun F hF => rest F fun x hx => ⟨(hF x hx).1, fun b => (hF x hx).2 (is _ b)⟩⟩


/-- If one integral of the state bounds the state and its slopes in a larger region, it bounds the state in each part of that region. -/
theorem whole_part {α α₂ α₃ β₃ β₂ β r r₂ L K : ℝ} (a : α ≤ α₂) (b : β₂ ≤ β) (rr : r ≤ r₂) {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} (cΨ : Continuous Ψ) (cΨ₁ : ∀ i, Continuous (Ψ₁ i))
    (small : ∫ q in box α β r₂, (‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) ≤ L * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2) : ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ L * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 := by
  have i₀ : IntegrableOn (fun q => ‖Ψ q‖ ^ 2) (box α β r₂) := (by fun_prop : Continuous fun q => ‖Ψ q‖ ^ 2).continuousOn.integrableOn_compact (box_compact α β r₂)
  have i₁ : IntegrableOn (fun q => ‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) (box α β r₂) := (by fun_prop : Continuous fun q => ‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2).continuousOn.integrableOn_compact (box_compact α β r₂)
  refine (setIntegral_mono_set i₀ (.of_forall fun q => by positivity) (Filter.Eventually.of_forall fun q hq => ?_)).trans ((integral_mono i₀ i₁ fun q => ?_).trans small)
  · exact ⟨⟨a.trans hq.1.1, hq.1.2.trans b⟩, fun x => (hq.2 x).trans rr⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)

/-- **Every state of a universe with one size and interacting fields contains time.** The places may act on each other through any smooth potential `V` that is positive at the sizes from `α` to `β`. The only condition on the state is on one single size `a₀` and on fields of at most `R₁`: below `R₁` there is at most `Θ` times as much of the state as below `R₀`, and its momenta are bounded by `P` (`Fieldwide.Bounded`). `Θ` and `P` can be any numbers, but the same for all `K`. Then nearly all of what the state says comes from starts that tell time all the way through the range of sizes: the starts that do not have together at most the share `ε` of the weight of those that do. -/
theorem every_state [CompleteSpace W] {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (many : 3 * (n + 1) ≤ 2 * m) (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) (self : ∀ q u v, ⟪E q u, v⟫_ℂ = ⟪u, E q v⟫_ℂ)
    {α α₁ α₂ β₂ β₁ β v C v' C₁ C₂ a₀ R₀ R₁ r : ℝ} (P Θ : ℝ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (w : α₂ < β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (flat : Fieldflow.Tame α β v C V E) (tame : Fieldhistories.Tame V N α₁ β₁ v' C₁ C₂) (v0 : 0 < v') (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hR : √n * (R₀ + 2 * (β - α) + 5) + (β - α) + 1 ≤ R₁)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → C₂ * δ < v' → 0 < ε → ∃ t₀, 0 < t₀ ∧ ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ → ∀ s₀ k₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, Throughout V E N α β α₁ β₁ t₀ (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Throughout V E N α β α₁ β₁ t₀ (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  have D0 : 0 < β - α := by linarith
  obtain ⟨α₃, hα₃⟩ : ∃ α₃, α₃ = (2 * α₂ + β₂) / 3 := ⟨_, rfl⟩
  obtain ⟨β₃, hβ₃⟩ : ∃ β₃, β₃ = (α₂ + 2 * β₂) / 3 := ⟨_, rfl⟩
  have a₃ : α₂ < α₃ := by linarith
  have b₃ : β₃ < β₂ := by linarith
  have w₃ : α₃ < β₃ := by linarith
  obtain ⟨L, Kₑ, L0, -, near⟩ := Fieldwide.wide (P := P) (Θ := Θ) (r₂ := R₀ + 2 * (β - α) + 4) (R₁ := R₁) flat h₀ ((a₁.trans a₂).trans a₃).le w₃ ((b₃.trans b₂).trans b₁).le R0 (by linarith) (le_trans (le_of_eq (by ring)) hR)
  rw [← hr] at near
  obtain ⟨R, c₀, R0', c0, h⟩ := all_way (r := r) (r₂ := R₀ + 2 * (β - α) + 4) (Kₑ := Kₑ) many sV sE sN self a₁ a₂ a₃ b₃ b₂ b₁ w₃.le (by linarith) tame v0 L0 even₀ wide (fun K Ψ Ψ₁ Ψ₂ => Solves univ K metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ ∧ Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂) (fun K Ψ Ψ₁ Ψ₂ h => h.1)
    fun K hK Ψ Ψ₁ Ψ₂ h => near K hK Ψ Ψ₁ Ψ₂ h.1 h.2
  refine ⟨R, c₀ / (L + 1), R0', by positivity, fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨t₀, t0, h⟩ := h δ ε δ0 few ε0
  refine ⟨t₀, t0, fun τ τ0 => ?_⟩
  obtain ⟨q, p, M, c, A, h⟩ := h τ τ0
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h η η0
  refine ⟨max K₀ Kₑ, K1.trans (le_max_left _ _), fun K hK Ψ Ψ₁ Ψ₂ so st s₀ k₀ => ?_⟩
  obtain ⟨G, hG, sum, rest⟩ := h K ((le_max_left _ _).trans hK) Ψ Ψ₁ Ψ₂ ⟨so, st⟩ s₀ k₀
  refine ⟨G, hG, le_trans ?_ sum, rest⟩
  have part := whole_part (r := r) (r₂ := R₀ + 2 * (β - α) + 4) (a₁.trans a₂).le (b₂.trans b₁).le (by linarith) (continuousOn_univ.mp so.cont) (fun i => continuousOn_univ.mp (so.cont₁ i)) (near K ((le_max_right _ _).trans hK) Ψ Ψ₁ Ψ₂ so st)
  have q0 : 0 ≤ ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  calc c₀ / (L + 1) / (1 + ε) * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ c₀ / (L + 1) / (1 + ε) * ((L + 1) * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = c₀ / (1 + ε) * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 := by field_simp

/-! ### Relativity -/

/-- With the content of relativity, whose energy is `h a` at the size `exp a`, the conditions of `Fieldflow` are only about the potential: a lower bound `v > 0` and a bound for its slope in the size. -/
theorem content_flat {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ 1 V) {h : ℝ → W →L[ℂ] W} (sh : ContDiff ℝ 1 h) (self : ∀ a u v, ⟪h a u, v⟫_ℂ = ⟪u, h a v⟫_ℂ) {α β v C₁ : ℝ} (v0 : 0 < v) (low : ∀ q, q 0 ∈ Icc α β → v ≤ V q) (rate : ∀ q, q 0 ∈ Icc α β → |hill V q 0| ≤ C₁ * V q) : ∃ C, Fieldflow.Tame α β v C V (content h) := by
  have sc : ContDiff ℝ 1 fun a : ℝ => Real.exp (3 * a) • h a := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul sh
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc α β) sc.continuous.continuousOn
  obtain ⟨B', hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc α β) (sc.continuous_deriv le_rfl).continuousOn
  obtain ⟨C, hC⟩ : ∃ C, C = max (max C₁ 0) (max (B / v) (B' / v)) := ⟨_, rfl⟩
  have c0 : 0 ≤ C := by rw [hC]; exact (le_max_right _ _).trans (le_max_left _ _)
  have c1 : C₁ ≤ C := by rw [hC]; exact (le_max_left _ _).trans (le_max_left _ _)
  have c2 : B ≤ C * v := (div_le_iff₀ v0).mp (by rw [hC]; exact (le_max_left _ _).trans (le_max_right _ _))
  have c3 : B' ≤ C * v := (div_le_iff₀ v0).mp (by rw [hC]; exact (le_max_right _ _).trans (le_max_right _ _))
  have up : ∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc α β → C * v ≤ C * V q := fun q hq => mul_le_mul_of_nonneg_left (low q hq) c0
  refine ⟨C, v0, sV, content_smooth sh, fun q _ u w => ?_, low, fun q hq => ?_, fun q hq => (hB _ hq).trans (c2.trans (up q hq)), fun q hq => ?_⟩
  · rw [content, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, self]
  · exact (rate q hq).trans (mul_le_mul_of_nonneg_right c1 (v0.le.trans (low q hq)))
  · have d : HasFDerivAt (content (n := n) h) (((1 : ℝ →L[ℝ] ℝ).smulRight (deriv (fun a : ℝ => Real.exp (3 * a) • h a) (q 0))).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0)) q :=
      HasFDerivAt.comp q (g := fun a : ℝ => Real.exp (3 * a) • h a) ((sc.differentiable le_rfl) (q 0)).hasDerivAt.hasFDerivAt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).hasFDerivAt
    rw [d.fderiv]
    have e : along (0 : Fin (n + 1)) 0 = (1 : ℝ) := by simp [along]
    simpa [e] using (hB' _ hq).trans (c3.trans (up q hq))

/-- **A start tells the time of clocks at rest, all the way through a range of sizes.** From `z` there is a history of a universe of relativity with the potential `V` for a time `t`. Its sizes stay between `α₁` and `β₁`, and at the end it goes out of this range. The time `t` is at least `t₀`. For a whole number of steps `τ`, up to less than one step before the end, what the state says through the packet along this history obeys Schrödinger's equation with the energy `h a` of the content at the size `exp a` of this moment, up to `η`. The time is the one of clocks at rest. -/
def Lives (V : (Fin (n + 1) → ℝ) → ℝ) (h : ℝ → W →L[ℂ] W) (α₁ β₁ t₀ : ℝ) (M₀ : Fin (n + 1) → Fin (n + 1) → ℂ) (δ τ R η : ℝ) (q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ) (A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ) (K : ℝ) (Ψ : (Fin (n + 1) → ℝ) → W) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : Prop :=
  |-(z.2 0) ^ 2 + ∑ x : Fin n, z.2 x.succ ^ 2 + V z.1| ≤ δ ∧
  ∃ t q' p', Motion (timed V (content h) proper) t q' p' ∧ q' 0 = z.1 ∧ p' 0 = z.2 ∧ (∀ s ∈ Icc 0 t, q' s 0 ∈ Icc α₁ β₁) ∧ (q' t 0 = α₁ ∧ 0 < p' t 0 ∨ q' t 0 = β₁ ∧ p' t 0 < 0) ∧ t₀ ≤ t ∧
    ∃ j : ℕ, j * τ ≤ t ∧ t < (j + 1) * τ ∧ (∀ s ∈ Icc 0 (j * τ), q j z s = q' s) ∧ Motion (timed V (content h) proper) (j * τ) (q j z) (p j z) ∧ p j z 0 = z.2 ∧ Goes (timed V (content h) proper) (j * τ) (q j z) (p j z) (M j z) (c j z) (A j z) ∧ M j z 0 = M₀ ∧ c j z 0 = 1 ∧ A j z 0 = 0 ∧
      Schrodinger (fun s => h (q j z s 0)) (j * τ) η (answer K R (q j) (p j) (M j) (c j) (A j) Ψ z)

theorem lives {V : (Fin (n + 1) → ℝ) → ℝ} {h : ℝ → W →L[ℂ] W} {α β α₁ β₁ t₀ : ℝ} {k₀ : Set (Fin (n + 1) → ℝ)} {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} {δ τ R η : ℝ} {q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ} {K : ℝ} {Ψ : (Fin (n + 1) → ℝ) → W} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)}
    (t : Throughout V (content h) proper α β α₁ β₁ t₀ k₀ M₀ δ τ R η q p M c A K Ψ z) : Lives V h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ z := by
  obtain ⟨t, q', p', y, q0, p0, stays, leaves, long, j, le, lt, tells, same⟩ := t
  have time := tells.time
  simp only [proper_content] at time
  exact ⟨tells.rule, t, q', p', y, q0, p0, stays, leaves, long, j, le, lt, same, tells.history, tells.start.2, tells.packet, tells.shape.1, tells.shape.2.1, tells.shape.2.2, time⟩

/-- A start that tells time all the way is one of the starts that are counted: its place is in `k₀`. -/
theorem good_place {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {α β α₁ β₁ t₀ : ℝ} {k₀ : Set (Fin (n + 1) → ℝ)} {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} {δ τ R η : ℝ} {q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ} {K : ℝ} {Ψ : (Fin (n + 1) → ℝ) → W} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)}
    (t : Throughout V E N α β α₁ β₁ t₀ k₀ M₀ δ τ R η q p M c A K Ψ z) : z.1 ∈ k₀ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, tells, _⟩ := t
  exact tells.place

/-- **Time in every state of a universe of relativity with one size**, for any smooth potential `V` that is at least `v > 0` between the sizes `α` and `β` and whose slope in the size is at most `C₁ V` there. The time is the one of clocks at rest. -/
theorem every_state_at_rest [CompleteSpace W] {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) V) {h : ℝ → W →L[ℂ] W} (sh : ContDiff ℝ (2 * (n + 1) + 1 : ℕ) h) (self : ∀ a u v, ⟪h a u, v⟫_ℂ = ⟪u, h a v⟫_ℂ)
    {α α₁ α₂ β₂ β₁ β v C₁ a₀ R₀ R₁ r : ℝ} (v0 : 0 < v) (low : ∀ q, q 0 ∈ Icc α β → v ≤ V q) (rate : ∀ q, q 0 ∈ Icc α β → |hill V q 0| ≤ C₁ * V q) (P Θ : ℝ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (w : α₂ < β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hR : √n * (R₀ + 2 * (β - α) + 5) + (β - α) + 1 ≤ R₁)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < v → 0 < ε → ∃ t₀, 0 < t₀ ∧ ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂,
      Solves univ K metric 0 0 0 0 V (content h) Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ → ∀ s₀ k₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ Lives V h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Lives V h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  obtain ⟨C, flat⟩ := content_flat (sV.of_le (by norm_cast; omega)) (sh.of_le (by norm_cast; omega)) self v0 low rate
  have self' : ∀ (q : Fin (n + 1) → ℝ) u v, ⟪content h q u, v⟫_ℂ = ⟪u, content h q v⟫_ℂ := fun q u v => by
    rw [content, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, self]
  have sub : ∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc α₁ β₁ → q 0 ∈ Icc α β := fun q hq => ⟨a₁.le.trans hq.1, hq.2.trans b₁.le⟩
  have t := Fieldhistories.relativity_tame (n := n) (fun _ => ∅) one_pos 0 α₁ β₁
  have tame : Fieldhistories.Tame V proper α₁ β₁ v (max C₁ 6) (Real.exp (3 * (β₁ - α₁))) :=
    ⟨fun q hq => low q (sub q hq), fun q hq => (rate q (sub q hq)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (v0.le.trans (low q (sub q hq)))), t.pos, t.pace, fun q hq => (t.lapse q hq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (t.pos q hq).le)⟩
  obtain ⟨R, c₀, R0', c0, H⟩ := every_state (m := 2 * (n + 1)) (N := proper) (by omega) sV (content_smooth sh) proper_smooth self' P Θ a₁ a₂ w b₂ b₁ flat tame v0 h₀ R0 hr hR even₀ wide
  refine ⟨R, c₀, R0', c0, fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨t₀, t0, H⟩ := H δ ε δ0 few ε0
  refine ⟨t₀, t0, fun τ τ0 => ?_⟩
  obtain ⟨q, p, M, c, A, H⟩ := H τ τ0
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, H⟩ := H η η0
  refine ⟨K₀, K1, fun K hK Ψ Ψ₁ Ψ₂ so st s₀ k₀ => ?_⟩
  obtain ⟨G, hG, sum, rest⟩ := H K hK Ψ Ψ₁ Ψ₂ so st s₀ k₀
  exact ⟨G, fun x hx => ⟨good_place (hG x hx), lives (hG x hx)⟩, sum, fun F hF => rest F fun x hx => ⟨(hF x hx).1, fun b => (hF x hx).2 (lives b)⟩⟩

/-- **Time in every state of a flat universe of relativity with interacting fields.** The universe has one size `exp a`, a positive energy `Λ` of empty space, and a field with the mass `μ` at `n` places; each place acts on its neighbours `nb x`. It contains any matter with an energy `h a`, a bounded self-adjoint operator that can depend on the size. The state obeys the equation without time. At one size `a₀` it is not mainly at large fields, and its momenta are bounded (`Fieldwide.Bounded`). Then nearly all of what the state says between the sizes `α₁` and `β₁` comes from starts that tell the time of clocks at rest until the universe leaves this range of sizes. -/
theorem every_state_of_relativity [CompleteSpace W] (nb : Fin n → Finset (Fin n)) {Λ : ℝ} (Λ0 : 0 < Λ) (μ : ℝ) {h : ℝ → W →L[ℂ] W} (sh : ContDiff ℝ (2 * (n + 1) + 1 : ℕ) h) (self : ∀ a u v, ⟪h a u, v⟫_ℂ = ⟪u, h a v⟫_ℂ)
    {α α₁ α₂ β₂ β₁ β a₀ R₀ R₁ r : ℝ} (P Θ : ℝ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (w : α₂ < β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hR : √n * (R₀ + 2 * (β - α) + 5) + (β - α) + 1 ≤ R₁)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < Real.exp (6 * α) * Λ → 0 < ε → ∃ t₀, 0 < t₀ ∧ ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂,
      Solves univ K metric 0 0 0 0 (energy nb Λ μ) (content h) Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ → ∀ s₀ k₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ Lives (energy nb Λ μ) h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Lives (energy nb Λ μ) h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  have t := Fieldhistories.relativity_tame (n := n) nb Λ0 μ α β
  exact every_state_at_rest (energy_smooth nb Λ μ) sh self (by positivity) t.low t.rate P Θ a₁ a₂ w b₂ b₁ h₀ R0 hr hR even₀ wide

#print axioms long
#print axioms all_way
#print axioms whole_part
#print axioms every_state
#print axioms content_flat
#print axioms lives
#print axioms good_place
#print axioms every_state_at_rest
#print axioms every_state_of_relativity
end Allthrough
