import Vacuum

/- Time without a motion of the states. In quantum theory one is used to states that move on with time. For a field in a space that grows there may be no such motion, even if the law of its waves is known: no map of the states takes the questions at one time to the same questions at another time. For gravitational waves in a closed universe with a big bang this was found by Torre. Here is a short proof for any field in its vacuum (`unmoved`). It compares how strongly the values of very short waves spread at the two times. The other states do not matter, because they hardly change what such short waves show (`fades`). -/
namespace Unmoved
open Filter Topology Complex Kicks Vacuum
open scoped InnerProductSpace

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {K : Type*} [AddCommGroup K] [Module ℝ K] {W : K → J ≃ₗᵢ[ℂ] J} {σ μ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ} {Ω : J}

/-- **Questions about shorter and shorter waves.** Any given wave `f` has less and less to do with them, but their own spread comes near to `a`. -/
structure Fades (σ μ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ) (h : ℕ → K) (a : ℝ) : Prop where
  kick : ∀ f, Tendsto (fun n => σ (h n) f) atTop (𝓝 0)
  spread : ∀ f, Tendsto (fun n => μ (h n) f) atTop (𝓝 0)
  own : Tendsto (fun n => μ (h n) (h n)) atTop (𝓝 a)

omit [InnerProductSpace ℂ J] in
/-- If the numbers `F n x` have the limit `L x` for the states in `D`, and none of them changes fast with the state, then this holds for all states near those in `D`. -/
theorem spreads {F : ℕ → J → ℂ} {L : J → ℂ} {C : ℝ} (hF : ∀ n x z, ‖F n x - F n z‖ ≤ C * ‖x - z‖) (hL : ∀ x z, ‖L x - L z‖ ≤ C * ‖x - z‖) {D : Set J} (de : Dense D) (h : ∀ x ∈ D, Tendsto (fun n => F n x) atTop (𝓝 (L x))) (x : J) : Tendsto (fun n => F n x) atTop (𝓝 (L x)) := by
  rw [Metric.tendsto_atTop]
  intro ε ε0
  have p : 0 < ε / (3 * (|C| + 1)) := by positivity
  obtain ⟨z, zD, hz⟩ := Metric.mem_closure_iff.mp (de x) _ p
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h z zD) (ε / 3) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h₁ := hN n hn
  rw [dist_eq_norm] at h₁ hz ⊢
  rw [lt_div_iff₀ (by positivity)] at hz
  have small : C * ‖x - z‖ < ε / 3 := by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg (x - z)), norm_nonneg (x - z)]
  have h₂ := hF n x z
  have h₃ := hL z x
  rw [norm_sub_rev z x] at h₃
  have e : F n x - L x = (F n x - F n z) + (F n z - L z) + (L z - L x) := by ring
  rw [e]
  refine (norm_add_le _ _).trans_lt ((add_le_add (norm_add_le _ _) le_rfl).trans_lt ?_)
  linarith

/-- **All states give the same answer to the questions about very short waves.** What the answer is depends on the spread `a` only. -/
theorem fades (w : Weyl W σ) (o : Rest W μ Ω) {h : ℕ → K} {a : ℝ} (f : Fades σ μ h a) (y x : J) : Tendsto (fun n => ⟪y, W (h n) x⟫_ℂ) atTop (𝓝 ((Real.exp (-(a / 2)) : ℂ) * ⟪y, x⟫_ℂ)) := by
  have waves : ∀ g k, Tendsto (fun n => ⟪W g Ω, W (h n) (W k Ω)⟫_ℂ) atTop (𝓝 ((Real.exp (-(a / 2)) : ℂ) * ⟪W g Ω, W k Ω⟫_ℂ)) := fun g k => by
    have eq : ∀ l, ⟪W g Ω, W l (W k Ω)⟫_ℂ = exp (I * (σ l k + σ l g : ℝ)) * (Real.exp (-(μ l l + 2 * μ l (k - g)) / 2) : ℂ) * ⟪W g Ω, W k Ω⟫_ℂ := fun l => by
      rw [Drawn.across w, Drawn.across w, w.add l k, map_smul, w.add (-g) (l + k), w.add (-g) k, smul_smul, inner_smul_right, inner_smul_right, show -g + (l + k) = l + (k - g) by abel, show -g + k = k - g by abel, o.mean, o.mean]
      push_cast
      rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
      congr 1
      simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, o.sym (k - g) l, w.anti g l]
      push_cast
      ring
    simp only [eq]
    have t₁ : Tendsto (fun n => exp (I * (σ (h n) k + σ (h n) g : ℝ))) atTop (𝓝 1) := by
      have c : Continuous fun s : ℝ => exp (I * (s : ℂ)) := by fun_prop
      have := (c.tendsto 0).comp (by simpa using (f.kick k).add (f.kick g))
      simpa [Function.comp_def] using this
    have t₂ : Tendsto (fun n => (Real.exp (-(μ (h n) (h n) + 2 * μ (h n) (k - g)) / 2) : ℂ)) atTop (𝓝 (Real.exp (-(a / 2)) : ℂ)) := by
      have c : Continuous fun s : ℝ => (Real.exp (-s / 2) : ℂ) := by fun_prop
      have := (c.tendsto a).comp (show Tendsto (fun n => μ (h n) (h n) + 2 * μ (h n) (k - g)) atTop (𝓝 a) by have := f.own.add ((f.spread (k - g)).const_mul 2); rwa [mul_zero, add_zero] at this)
      rw [neg_div] at this
      exact this
    simpa using (t₁.mul t₂).mul_const ⟪W g Ω, W k Ω⟫_ℂ
  have right : ∀ g, ∀ x ∈ Made W Ω, Tendsto (fun n => ⟪W g Ω, W (h n) x⟫_ℂ) atTop (𝓝 ((Real.exp (-(a / 2)) : ℂ) * ⟪W g Ω, x⟫_ℂ)) := fun g x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact waves g k
    | zero => simp
    | add x z _ _ hx hz => simpa only [map_add, inner_add_right, mul_add] using hx.add hz
    | smul r x _ hx => simpa only [map_smul, inner_smul_right, mul_left_comm] using hx.const_mul r
  have small : ∀ (v z : J), ‖(Real.exp (-(a / 2)) : ℂ) * ⟪v, z⟫_ℂ‖ ≤ max 1 (Real.exp (-(a / 2))) * (‖v‖ * ‖z‖) := fun v z => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (le_max_right _ _) (norm_inner_le_norm _ _) (norm_nonneg _) (zero_le_one.trans (le_max_left _ _))
  have small' : ∀ n (v z : J), ‖⟪v, W (h n) z⟫_ℂ‖ ≤ max 1 (Real.exp (-(a / 2))) * (‖v‖ * ‖z‖) := fun n v z => by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(W (h n)).norm_map]
    exact le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_left _ _)
  have left : ∀ y ∈ Made W Ω, ∀ x, Tendsto (fun n => ⟪y, W (h n) x⟫_ℂ) atTop (𝓝 ((Real.exp (-(a / 2)) : ℂ) * ⟪y, x⟫_ℂ)) := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      refine spreads (F := fun n x => ⟪W g Ω, W (h n) x⟫_ℂ) (L := fun x => (Real.exp (-(a / 2)) : ℂ) * ⟪W g Ω, x⟫_ℂ) (C := max 1 (Real.exp (-(a / 2))) * ‖W g Ω‖) (fun n x z => ?_) (fun x z => ?_) o.all (right g)
      · rw [← inner_sub_right, ← map_sub, mul_assoc]; exact small' _ _ _
      · rw [← mul_sub, ← inner_sub_right, mul_assoc]; exact small _ _
    | zero => simp
    | add y z _ _ hy hz => exact fun x => by simpa only [inner_add_left, mul_add] using (hy x).add (hz x)
    | smul r y _ hy => exact fun x => by simpa only [inner_smul_left, mul_left_comm] using (hy x).const_mul (starRingEnd ℂ r)
  refine spreads (F := fun n y => ⟪y, W (h n) x⟫_ℂ) (L := fun y => (Real.exp (-(a / 2)) : ℂ) * ⟪y, x⟫_ℂ) (C := max 1 (Real.exp (-(a / 2))) * ‖x‖) (fun n y z => ?_) (fun y z => ?_) o.all (fun y hy => left y hy x) y
  · rw [← inner_sub_left, mul_assoc, mul_comm ‖x‖]; exact small' _ _ _
  · rw [← mul_sub, ← inner_sub_left, mul_assoc, mul_comm ‖x‖]; exact small _ _

/-- **No motion takes the one row of questions to the other one**, if their spreads `a` and `b` come out differently. -/
theorem unmoved [Nontrivial J] (w : Weyl W σ) (o : Rest W μ Ω) {h k : ℕ → K} {a b : ℝ} (f : Fades σ μ h a) (g : Fades σ μ k b) (ne : a ≠ b) : ¬∃ U : J ≃ₗᵢ[ℂ] J, ∀ n x, U (W (h n) x) = W (k n) (U x) := by
  rintro ⟨U, hU⟩
  obtain ⟨x, x0⟩ := exists_ne (0 : J)
  have h₁ := fades w o f x x
  have h₂ := fades w o g (U x) (U x)
  simp only [← hU, U.inner_map_map] at h₂
  have e := tendsto_nhds_unique h₁ h₂
  have e := mul_right_cancel₀ (inner_self_ne_zero.mpr x0) e
  have e := Real.exp_injective (ofReal_injective e)
  exact ne (by linarith)

variable {R Q : Type*} [AddCommGroup Q] [Module ℝ Q]

/-- **Two occasions with different spreads are not connected by any motion of the states.** `χ n` is a row of questions about shorter and shorter waves, and `ι r` says which wave a question adds on the occasion `r`. So `b` is not later than `a` in the first sense, which asks for a motion. -/
theorem not_later [Nontrivial J] (w : Weyl W σ) (o : Rest W μ Ω) {ι : R → Q ≃ₗ[ℝ] K} {r t : R} {χ : ℕ → Q} {a b : ℝ} (f : Fades σ μ (fun n => ι r (χ n)) a) (g : Fades σ μ (fun n => ι t (χ n)) b) (ne : a ≠ b) :
    ¬Upward.Later (fun r q => (W (ι r q)).toContinuousLinearEquiv.toContinuousLinearMap) r t := by
  rintro ⟨c, V, -, -, c1, -, mv, -⟩
  refine unmoved w o f g ne ⟨V 1, fun n x => ?_⟩
  have := mv 1 (χ n) x
  rw [c1] at this
  exact this

#print axioms fades
#print axioms unmoved
#print axioms not_later
end Unmoved
