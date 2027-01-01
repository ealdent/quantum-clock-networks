import Mixedinside

/- **One state and a mixture of black holes differ only as far as the contents of the black holes have something in common.**

`Mixedinside` shows that a state without time, whose edges are a sum of quick waves, answers questions about the content like a mixture, if the range of sizes stays fixed while `κ` grows. A sum of waves is still a sum. It shows in questions about the sizes of space that are as fine as `1 / κ`, for example in a set of many narrow strips.

**What is proved here** (`finely`). Take the difference between the answers of the state and of the mixture at each size of space, without its sign, and add it up over the sizes. This number bounds the difference for every question about the sizes together with `A`, for any weight and any set, however fine it is and however it depends on `κ`. It is at most `C ‖A‖ / κ`, and the sum of `‖⟪φ i, A (φ j)⟫‖` over each two different black holes (`common`). So if the contents of two black holes are at right angles at the same sizes of space, and stay so for the question `A`, nothing in the answers shows that the state is a sum.

`Sumshows` shows the opposite: if the contents have something in common, the sum shows. `Clockapart` shows that a clock sets them apart.

What this does not show. Questions about the momenta of the sizes of space are not treated. They compare the state at two different sizes. -/
namespace Finely
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Everyinside Timeinside Heavyroad Mixedholes Mixedanswers Mixedinside Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- What the sum of the stories can add to an answer at given sizes of space: for each two of them the size of what they have in common, as seen by the question `A`. -/
noncomputable def common (A : W →L[ℂ] W) (φ : ι → W) : ℝ := ∑ i, ∑ j, if i = j then 0 else ‖⟪φ i, A (φ j)⟫_ℂ‖

theorem common_nonneg (A : W →L[ℂ] W) (φ : ι → W) : 0 ≤ common A φ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity

/-- At one place a sum of waves answers like a mixture, up to what the stories have in common. -/
theorem at_sizes (A : W →L[ℂ] W) (κ : ℝ) (x : ι → ℝ) (φ : ι → W) :
    ‖⟪∑ i, turn (κ * x i) • φ i, A (∑ i, turn (κ * x i) • φ i)⟫_ℂ - ∑ i, ⟪φ i, A (φ i)⟫_ℂ‖ ≤ common A φ := by
  have e : ⟪∑ i, turn (κ * x i) • φ i, A (∑ i, turn (κ * x i) • φ i)⟫_ℂ - ∑ i, ⟪φ i, A (φ i)⟫_ℂ = ∑ i, ∑ j, if i = j then 0 else turn (κ * (x j - x i)) * ⟪φ i, A (φ j)⟫_ℂ := by
    rw [map_sum, sum_inner, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    simp only [cross]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ (fun j => if i = j then (0 : ℂ) else _) (Finset.mem_univ i), if_pos rfl, zero_add, sub_self, mul_zero, show turn 0 = 1 by simp [turn], one_mul, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun j hj => (if_neg (Finset.ne_of_mem_erase hj).symm).symm
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  split_ifs
  · rw [norm_zero]
  · rw [norm_mul, turn_norm, one_mul]

theorem common_cont (A : W →L[ℂ] W) {φ : ι → ℝ → ℝ → W} (φc : ∀ i, Continuous fun p : ℝ × ℝ => φ i p.1 p.2) : Continuous fun p : ℝ × ℝ => common A fun i => φ i p.1 p.2 :=
  continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => by
    split_ifs
    · exact continuous_const
    · exact ((φc i).inner (𝕜 := ℂ) (A.continuous.comp (φc j))).norm

theorem inn {f : ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) (a b : ℝ) : Continuous fun s => ∫ c in a..b, f s c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf _ _

theorem ro {f : ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) (s : ℝ) : Continuous (f s) := by
  have := hf.comp (Continuous.prodMk_right s)
  exact this

/-- Sums over the sizes of space keep the order. -/
theorem mono {f g : ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) {s₀ s₁ u v : ℝ} (h1 : s₀ ≤ s₁) (k1 : u ≤ v) (le : ∀ s ∈ Icc s₀ s₁, ∀ c ∈ Icc u v, f s c ≤ g s c) :
    ∫ s in s₀..s₁, ∫ c in u..v, f s c ≤ ∫ s in s₀..s₁, ∫ c in u..v, g s c :=
  intervalIntegral.integral_mono_on h1 ((inn hf u v).intervalIntegrable _ _) ((inn hg u v).intervalIntegrable _ _) fun s hs =>
    intervalIntegral.integral_mono_on k1 ((ro hf s).intervalIntegrable _ _) ((ro hg s).intervalIntegrable _ _) fun c hc => le s hs c hc

theorem plus {f g : ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) (s₀ s₁ u v : ℝ) :
    ∫ s in s₀..s₁, ∫ c in u..v, (f s c + g s c) = (∫ s in s₀..s₁, ∫ c in u..v, f s c) + ∫ s in s₀..s₁, ∫ c in u..v, g s c := by
  have l : ∀ s, ∫ c in u..v, (f s c + g s c) = (∫ c in u..v, f s c) + ∫ c in u..v, g s c := fun s => intervalIntegral.integral_add ((ro hf s).intervalIntegrable _ _) ((ro hg s).intervalIntegrable _ _)
  simp only [l]
  exact intervalIntegral.integral_add ((inn hf u v).intervalIntegrable _ _) ((inn hg u v).intervalIntegrable _ _)

theorem times (k : ℝ) (f : ℝ → ℝ → ℝ) (s₀ s₁ u v : ℝ) : ∫ s in s₀..s₁, ∫ c in u..v, k * f s c = k * ∫ s in s₀..s₁, ∫ c in u..v, f s c := by
  simp only [intervalIntegral.integral_const_mul]

/-- A state that is close to a sum of waves answers every question like this sum, however fine the question is in the sizes of space. -/
theorem sum_near {κ T c₀ c₁ C B : ℝ} (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁) (κ1 : 1 ≤ κ) {S Ψ : ℝ → ℝ → W} (Sc : Continuous fun p : ℝ × ℝ => S p.1 p.2) (Ψc : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2)
    (hB : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖S s c‖ ≤ B) (near : ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖Ψ s c - S s c‖ ^ 2 ≤ C / κ ^ 2)
    (A : W →L[ℂ] W) {s₀ s₁ u v : ℝ} (h0 : 0 ≤ s₀) (h1 : s₀ ≤ s₁) (h2 : s₁ ≤ T) (k0 : c₀ ≤ u) (k1 : u ≤ v) (k2 : v ≤ c₁) :
    ∫ s in s₀..s₁, ∫ c in u..v, ‖⟪Ψ s c, A (Ψ s c)⟫_ℂ - ⟪S s c, A (S s c)⟫_ℂ‖ ≤ (3 * C + T * ((c₁ - c₀) * B ^ 2)) * ‖A‖ / κ := by
  have κ0 : 0 < κ := one_pos.trans_le κ1
  have i0 : 0 < 1 / κ := by positivity
  have i2 : 1 / κ ≤ 2 := ((div_le_one κ0).mpr κ1).trans (by norm_num)
  have D2 : Continuous fun p : ℝ × ℝ => ‖Ψ p.1 p.2 - S p.1 p.2‖ ^ 2 := (Ψc.sub Sc).norm.pow 2
  have S2 : Continuous fun p : ℝ × ℝ => ‖S p.1 p.2‖ ^ 2 := Sc.norm.pow 2
  have le : Continuous fun p : ℝ × ℝ => ‖⟪Ψ p.1 p.2, A (Ψ p.1 p.2)⟫_ℂ - ⟪S p.1 p.2, A (S p.1 p.2)⟫_ℂ‖ := ((Ψc.inner (𝕜 := ℂ) (A.continuous.comp Ψc)).sub (Sc.inner (𝕜 := ℂ) (A.continuous.comp Sc))).norm
  have d2 : Continuous fun p : ℝ × ℝ => 3 / (1 / κ) * ‖Ψ p.1 p.2 - S p.1 p.2‖ ^ 2 := continuous_const.mul D2
  have s2 : Continuous fun p : ℝ × ℝ => 1 / κ * ‖S p.1 p.2‖ ^ 2 := continuous_const.mul S2
  have rc : Continuous fun p : ℝ × ℝ => ‖A‖ * (3 / (1 / κ) * ‖Ψ p.1 p.2 - S p.1 p.2‖ ^ 2 + 1 / κ * ‖S p.1 p.2‖ ^ 2) := continuous_const.mul (d2.add s2)
  refine (mono (f := fun s c => ‖⟪Ψ s c, A (Ψ s c)⟫_ℂ - ⟪S s c, A (S s c)⟫_ℂ‖) (g := fun s c => ‖A‖ * (3 / (1 / κ) * ‖Ψ s c - S s c‖ ^ 2 + 1 / κ * ‖S s c‖ ^ 2)) le rc h1 k1 fun s _ c _ => ask_near A i0 i2 (Ψ s c) (S s c)).trans ?_
  refine (part_le (f := fun s c => ‖A‖ * (3 / (1 / κ) * ‖Ψ s c - S s c‖ ^ 2 + 1 / κ * ‖S s c‖ ^ 2)) rc (fun s c => by positivity) h0 h1 h2 k0 k1 k2).trans ?_
  have b : ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖S s c‖ ^ 2 ≤ T * ((c₁ - c₀) * B ^ 2) := by
    refine (mono (f := fun s c => ‖S s c‖ ^ 2) (g := fun _ _ => B ^ 2) S2 continuous_const T0 c01 fun s hs c hc => pow_le_pow_left₀ (norm_nonneg _) (hB s hs c hc) 2).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, sub_zero]
  rw [times ‖A‖ fun s c => 3 / (1 / κ) * ‖Ψ s c - S s c‖ ^ 2 + 1 / κ * ‖S s c‖ ^ 2, plus (f := fun s c => 3 / (1 / κ) * ‖Ψ s c - S s c‖ ^ 2) (g := fun s c => 1 / κ * ‖S s c‖ ^ 2) d2 s2,
    times (3 / (1 / κ)) fun s c => ‖Ψ s c - S s c‖ ^ 2, times (1 / κ) fun s c => ‖S s c‖ ^ 2]
  calc _ ≤ ‖A‖ * (3 / (1 / κ) * (C / κ ^ 2) + 1 / κ * (T * ((c₁ - c₀) * B ^ 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left near (by positivity)) (mul_le_mul_of_nonneg_left b i0.le)) (norm_nonneg _)
    _ = _ := by field_simp

omit [DecidableEq ι] in
theorem sum_cont (κ : ℝ) (q : ι → ℝ) {φ : ι → ℝ → ℝ → W} (φc : ∀ i, Continuous fun p : ℝ × ℝ => φ i p.1 p.2) : Continuous fun p : ℝ × ℝ => ∑ i, tale κ (q i) (φ i) p.1 p.2 :=
  continuous_finset_sum _ fun i _ => (beat_cont κ (q i)).smul (φc i)

/-- **The difference between one state and a mixture, added up over all sizes of space without regard to sign.** -/
theorem add_over {κ T c₀ c₁ C B : ℝ} (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁) (κ1 : 1 ≤ κ) {q : ι → ℝ} {φ : ι → ℝ → ℝ → W} (φc : ∀ i, Continuous fun p : ℝ × ℝ => φ i p.1 p.2) {Ψ : ℝ → ℝ → W} (Ψc : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2)
    (hB : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖∑ i, tale κ (q i) (φ i) s c‖ ≤ B) (near : ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖Ψ s c - ∑ i, tale κ (q i) (φ i) s c‖ ^ 2 ≤ C / κ ^ 2)
    (A : W →L[ℂ] W) {s₀ s₁ u v : ℝ} (h0 : 0 ≤ s₀) (h1 : s₀ ≤ s₁) (h2 : s₁ ≤ T) (k0 : c₀ ≤ u) (k1 : u ≤ v) (k2 : v ≤ c₁) :
    ∫ s in s₀..s₁, ∫ c in u..v, ‖⟪Ψ s c, A (Ψ s c)⟫_ℂ - ∑ i, ⟪φ i s c, A (φ i s c)⟫_ℂ‖ ≤
      (3 * C + T * ((c₁ - c₀) * B ^ 2)) * ‖A‖ / κ + ∫ s in s₀..s₁, ∫ c in u..v, common A fun i => φ i s c := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ → W, S = fun s c => ∑ i, tale κ (q i) (φ i) s c := ⟨_, rfl⟩
  have Sc : Continuous fun p : ℝ × ℝ => S p.1 p.2 := by
    rw [hS]
    exact sum_cont κ q φc
  have co := common_cont A φc
  have le : Continuous fun p : ℝ × ℝ => ‖⟪Ψ p.1 p.2, A (Ψ p.1 p.2)⟫_ℂ - ∑ i, ⟪φ i p.1 p.2, A (φ i p.1 p.2)⟫_ℂ‖ :=
    ((Ψc.inner (𝕜 := ℂ) (A.continuous.comp Ψc)).sub (continuous_finset_sum _ fun i _ => (φc i).inner (𝕜 := ℂ) (A.continuous.comp (φc i)))).norm
  have ds : Continuous fun p : ℝ × ℝ => ‖⟪Ψ p.1 p.2, A (Ψ p.1 p.2)⟫_ℂ - ⟪S p.1 p.2, A (S p.1 p.2)⟫_ℂ‖ := ((Ψc.inner (𝕜 := ℂ) (A.continuous.comp Ψc)).sub (Sc.inner (𝕜 := ℂ) (A.continuous.comp Sc))).norm
  have n := sum_near T0 c01 κ1 (S := S) Sc Ψc (by rw [hS]; exact hB) (by rw [hS]; exact near) A h0 h1 h2 k0 k1 k2
  refine (mono (f := fun s c => ‖⟪Ψ s c, A (Ψ s c)⟫_ℂ - ∑ i, ⟪φ i s c, A (φ i s c)⟫_ℂ‖) (g := fun s c => ‖⟪Ψ s c, A (Ψ s c)⟫_ℂ - ⟪S s c, A (S s c)⟫_ℂ‖ + common A fun i => φ i s c) le (ds.add co) h1 k1 fun s _ c _ => ?_).trans ?_
  · have b : ‖⟪S s c, A (S s c)⟫_ℂ - ∑ i, ⟪φ i s c, A (φ i s c)⟫_ℂ‖ ≤ common A fun i => φ i s c := by
      rw [hS]
      exact at_sizes A κ (fun i => c / q i + q i * s) fun i => φ i s c
    calc _ = ‖(⟪Ψ s c, A (Ψ s c)⟫_ℂ - ⟪S s c, A (S s c)⟫_ℂ) + (⟪S s c, A (S s c)⟫_ℂ - ∑ i, ⟪φ i s c, A (φ i s c)⟫_ℂ)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl b)
  · rw [plus (f := fun s c => ‖⟪Ψ s c, A (Ψ s c)⟫_ℂ - ⟪S s c, A (S s c)⟫_ℂ‖) (g := fun s c => common A fun i => φ i s c) ds co]
    exact add_le_add n le_rfl

variable [CompleteSpace W]

omit [DecidableEq ι] in
/-- The stories of `Mixedinside.inside`, with their smoothness. -/
theorem stories {h h₁ h₂ : ℝ → ℝ → W →L[ℂ] W} (w : Timeinside.Within h h₁ h₂) {T c₀ c₁ : ℝ} (T0 : 0 < T) (c0 : 0 < c₀) (c01 : c₀ ≤ c₁) {q : ι → ℝ} (q0 : ∀ i, q i ≠ 0) (diff : Function.Injective q)
    {ξ ξ₁ ξ₂ : ι → ℝ → W} (ξc : ∀ i, Continuous (ξ₂ i)) (dξ : ∀ i c, HasDerivAt (ξ i) (ξ₁ i c) c) (dξ₁ : ∀ i c, HasDerivAt (ξ₁ i) (ξ₂ i c) c) :
    ∃ φ φc : ι → ℝ → ℝ → W, (∀ i, Continuous fun p : ℝ × ℝ => φ i p.1 p.2) ∧ (∀ i, Continuous fun p : ℝ × ℝ => φc i p.1 p.2) ∧ (∀ i s c, HasDerivAt (φ i s) (φc i s c) c) ∧ (∀ i c, φ i 0 c = ξ i c) ∧
      (∀ i n s, c₀ ≤ n + q i ^ 2 * s → HasDerivAt (fun s => φ i s (n + q i ^ 2 * s)) (-(Complex.I • q i • h s (n + q i ^ 2 * s) (φ i s (n + q i ^ 2 * s)))) s) ∧
      (∀ κ : ℝ, ∃ Ψ G : ℝ → ℝ → W, Timeless κ h T c₀ c₁ Ψ G ∧ (∀ s ∈ Icc 0 T, Ψ s c₀ = ∑ i, tale κ (q i) (φ i) s c₀) ∧ ∀ c ∈ Icc c₀ c₁, Ψ 0 c = ∑ i, tale κ (q i) (fun _ c => ξ i c) 0 c) ∧
      ∃ C κ₀ : ℝ, 0 ≤ C ∧ 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∀ Ψ G : ℝ → ℝ → W, Timeless κ h T c₀ c₁ Ψ G →
        (∀ s ∈ Icc 0 T, Ψ s c₀ = ∑ i, tale κ (q i) (φ i) s c₀) → (∀ c ∈ Icc c₀ c₁, Ψ 0 c = ∑ i, tale κ (q i) (fun _ c => ξ i c) 0 c) →
        ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖Ψ s c - ∑ i, tale κ (q i) (φ i) s c‖ ^ 2 ≤ C / κ ^ 2 := by
  choose φ φc φs φcs co start law len using fun i => courses w c0 (q0 i) (ξc i) (dξ i) (dξ₁ i)
  have same : ∀ κ Ψ G, Timeless κ (total κ (fun _ _ => 0) fun s c => h s (bend c₀ c)) T c₀ c₁ Ψ G ↔ Timeless κ h T c₀ c₁ Ψ G := fun κ Ψ G => by
    rw [no_mean]
    constructor
    · intro so
      exact ⟨so.whole, so.whole', so.along, fun s hs c hc => (so.inward s hs c hc).congr_deriv (by rw [bend_eq hc.1.le])⟩
    · intro so
      exact ⟨so.whole, so.whole', so.along, fun s hs c hc => (so.inward s hs c hc).congr_deriv (by rw [bend_eq hc.1.le])⟩
  have rides := fun i => as_ride (q0 i) (co i) T c₀ c₁
  have g : Family (fun _ _ => 0) (fun s c => h s (bend c₀ c)) T c₀ c₁ (fun i s c => c / q i + q i * s) (fun i _ _ => q i) (fun i _ _ => 1 / q i) (fun _ _ _ => 0) (fun _ _ _ => 0) φ φs φc φcs :=
    ⟨rides, fun _ => continuousOn_const, fun i _ _ c _ => hasDerivAt_const c _, fun i j ne s _ c _ e => ne (diff (by
      have := congrArg (fun x : ℝ => x⁻¹) e
      simpa using this))⟩
  have first : ∀ κ c, ∑ i, tale κ (q i) (fun _ c => ξ i c) 0 c = ∑ i, tale κ (q i) (φ i) 0 c := fun κ c => Finset.sum_congr rfl fun i _ => by
    simp only [tale, start]
  refine ⟨φ, φc, fun i => (co i).whole, fun i => (co i).wholec, fun i => (co i).inc, start, law, fun κ => ?_, ?_⟩
  · obtain ⟨Ψ, G, so, e1, e2⟩ := Mixedanswers.there_are T0.le c01 (filling w c0 T c₁) rides κ
    exact ⟨Ψ, G, (same κ Ψ G).mp so, e1, fun c hc => (e2 c hc).trans (first κ c).symm⟩
  · obtain ⟨C, κ₀, C0, k1, all⟩ := Mixedanswers.exact_edges T0 c01 one_pos (filling w c0 T c₁) g
    exact ⟨C, κ₀, C0, k1, fun κ hκ Ψ G so e1 e2 => (all κ hκ Ψ G ((same κ Ψ G).mpr so) e1 fun c hc => (e2 c hc).trans (first κ c)).1⟩

/-- **One state and a mixture of black holes differ only as far as the contents of the black holes have something in common.** The state is as in `Mixedinside.inside`. At each size of space take the difference between its answer to `A` and the answer of the mixture, and add up the sizes of these differences over all sizes of space. This bounds the difference for every question about the sizes together with `A`, however fine it is. The sum is at most `C ‖A‖ / κ`, and what the stories have in common (`common`). -/
theorem finely {h h₁ h₂ : ℝ → ℝ → W →L[ℂ] W} (w : Timeinside.Within h h₁ h₂) {T c₀ c₁ : ℝ} (T0 : 0 < T) (c0 : 0 < c₀) (c01 : c₀ ≤ c₁) {q : ι → ℝ} (q0 : ∀ i, q i ≠ 0) (diff : Function.Injective q)
    {ξ ξ₁ ξ₂ : ι → ℝ → W} (ξc : ∀ i, Continuous (ξ₂ i)) (dξ : ∀ i c, HasDerivAt (ξ i) (ξ₁ i c) c) (dξ₁ : ∀ i c, HasDerivAt (ξ₁ i) (ξ₂ i c) c) :
    ∃ φ : ι → ℝ → ℝ → W, (∀ i, Continuous fun p : ℝ × ℝ => φ i p.1 p.2) ∧ (∀ i c, φ i 0 c = ξ i c) ∧
      (∀ i n s, c₀ ≤ n + q i ^ 2 * s → HasDerivAt (fun s => φ i s (n + q i ^ 2 * s)) (-(Complex.I • q i • h s (n + q i ^ 2 * s) (φ i s (n + q i ^ 2 * s)))) s) ∧
      (∀ κ : ℝ, ∃ Ψ G : ℝ → ℝ → W, Timeless κ h T c₀ c₁ Ψ G ∧ (∀ s ∈ Icc 0 T, Ψ s c₀ = ∑ i, tale κ (q i) (φ i) s c₀) ∧ ∀ c ∈ Icc c₀ c₁, Ψ 0 c = ∑ i, tale κ (q i) (fun _ c => ξ i c) 0 c) ∧
      ∃ C κ₀ : ℝ, 0 ≤ C ∧ 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∀ Ψ G : ℝ → ℝ → W, Timeless κ h T c₀ c₁ Ψ G →
        (∀ s ∈ Icc 0 T, Ψ s c₀ = ∑ i, tale κ (q i) (φ i) s c₀) → (∀ c ∈ Icc c₀ c₁, Ψ 0 c = ∑ i, tale κ (q i) (fun _ c => ξ i c) 0 c) →
        ∀ A : W →L[ℂ] W, ∀ s₀ s₁ u v, 0 ≤ s₀ → s₀ ≤ s₁ → s₁ ≤ T → c₀ ≤ u → u ≤ v → v ≤ c₁ →
          ∫ s in s₀..s₁, ∫ c in u..v, ‖⟪Ψ s c, A (Ψ s c)⟫_ℂ - ∑ i, ⟪φ i s c, A (φ i s c)⟫_ℂ‖ ≤ C * ‖A‖ / κ + ∫ s in s₀..s₁, ∫ c in u..v, common A fun i => φ i s c := by
  obtain ⟨φ, φc, φw, -, -, start, law, ex, C, κ₀, C0, k1, all⟩ := stories w T0 c0 c01 q0 diff ξc dξ dξ₁
  have k : IsCompact (Icc 0 T ×ˢ Icc c₀ c₁) := isCompact_Icc.prod isCompact_Icc
  choose B hB using fun i => k.exists_bound_of_continuousOn (φw i).continuousOn
  have bound : ∀ κ, ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖∑ i, tale κ (q i) (φ i) s c‖ ≤ ∑ i, B i := fun κ s hs c hc => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [tale, norm_smul, beat_norm, one_mul]
    exact hB i (s, c) ⟨hs, hc⟩)
  have d0 : 0 ≤ c₁ - c₀ := sub_nonneg.mpr c01
  exact ⟨φ, φw, start, law, ex, 3 * C + T * ((c₁ - c₀) * (∑ i, B i) ^ 2), κ₀, by positivity, k1, fun κ hκ Ψ G so e1 e2 A s₀ s₁ u v h0 h1 h2 k0 k1' k2 =>
    add_over T0.le c01 (k1.trans hκ) φw so.whole (bound κ) (all κ hκ Ψ G so e1 e2) A h0 h1 h2 k0 k1' k2⟩

#print axioms common_nonneg
#print axioms at_sizes
#print axioms common_cont
#print axioms inn
#print axioms ro
#print axioms mono
#print axioms plus
#print axioms times
#print axioms sum_near
#print axioms sum_cont
#print axioms add_over
#print axioms stories
#print axioms finely
end Finely
