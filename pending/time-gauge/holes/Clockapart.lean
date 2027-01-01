import Finely
import Clockages
import Clockbeside

/- **With a good clock inside, a state without time answers every question about the sizes of space and about the other contents like a mixture of black holes.**

The content is a body with any energy `H` and a clock beside it (`Clockbeside`). The clock has `d` levels with the distance `ω`, all equally strong at the start, and it does not act on the body. The state is a solution of the equation without time. Its edges are a sum of finitely many quick waves, with the units `q i > 0` and with any smooth states `x i` of the body. At the first size the clock shows the same in each black hole.

**What is proved** (`no_sum_shows`). For every `ε > 0` there is a clock so good, and then a `κ₀` so large, that for all `κ ≥ κ₀` the following holds. Take the difference between the answers of the state and of the mixture at each size of space, without its sign, and add it up over all sizes from `s₀ > 0` on. The sum is at most `ε`, for every question `B` about the body. In each black hole of the mixture the body has the age that relativity gives there. So no question about the sizes of space and about the body shows that the state is a sum, however fine it is.

**Why.** At the same sizes of space the clock has different ages in different black holes (`Clockages.stay_apart`). A good clock has different readings at different ages, and states with different readings are at right angles, up to a small rest (`Clockbeside.good_clock`). So the clock is a record of the black hole. Without such a record the sum shows (`Sumshows`).

What this does not show. The clock must not be asked. A question that asks the clock and the sizes of space together can still show the sum. The same is true for questions about the momenta of the sizes of space. The clock is chosen first and `κ` second: a clock with more or higher levels needs a larger `κ`, because it must not change the black hole. At the first size of the sphere the clock has no record yet. That a clock on two ways at once is a record of its way is known for bodies in the field of the earth. Here it is proved for the black holes in one state without time. -/
namespace Clockapart
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Everyinside Timeinside Askedbody Finely Clockages Clockbeside Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- What two stories of a body with a clock have in common is small, if the clock has different readings in them. -/
theorem apart_by_clock {U : ℝ → V →L[ℂ] V} {d : ℕ} {ω η X : ℝ} {τ : ι → ℝ} {y : ι → V} (B : V →L[ℂ] V) (B1 : ‖B‖ ≤ 1) (X0 : 0 ≤ X) (hy : ∀ i, ‖U (τ i) (y i)‖ ≤ X) (η0 : 0 ≤ η) (hη : ∀ i j, i ≠ j → ‖shown d ω (τ i - τ j)‖ ≤ η) :
    common (each fun _ : Fin d => B) (fun i => jointly d U ω (τ i) (set d (y i))) ≤ (Fintype.card ι : ℝ) ^ 2 * (η * X ^ 2) := by
  have one : ∀ i j, (if i = j then 0 else ‖⟪jointly d U ω (τ i) (set d (y i)), (each fun _ : Fin d => B) (jointly d U ω (τ j) (set d (y j)))⟫_ℂ‖) ≤ η * X ^ 2 := fun i j => by
    split_ifs with e
    · positivity
    · rw [overlap, norm_mul]
      refine mul_le_mul (hη i j e) ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) η0
      rw [pow_two]
      refine mul_le_mul (hy i) ((B.le_opNorm _).trans ?_) (norm_nonneg _) X0
      exact (mul_le_of_le_one_left (norm_nonneg _) B1).trans (hy j)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => one i j).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

variable [CompleteSpace V]

omit [Fintype ι] [DecidableEq ι] in
/-- The stories of a body with a clock, told by the ages. -/
theorem told_all {H : V →L[ℂ] V} (hH : adjoint H = H) {U : ℝ → V →L[ℂ] V} (U0 : U 0 = ContinuousLinearMap.id ℂ V) (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t) {r q c₀ ω : ℝ} {d : ℕ} (q0 : 0 < q) (c0 : 0 < c₀) {x : ℝ → V} {φ : ℝ → ℝ → Both d V}
    (start : ∀ c, φ 0 c = set d (x c)) (law : ∀ n s, c₀ ≤ n + q ^ 2 * s → HasDerivAt (fun s => φ s (n + q ^ 2 * s)) (-(Complex.I • q • calm r (joint d H ω) s (n + q ^ 2 * s) (φ s (n + q ^ 2 * s)))) s) {s c : ℝ} (s0 : 0 ≤ s) (from_start : c₀ ≤ c - q ^ 2 * s) :
    φ s c = jointly d U ω (age r q s c) (set d (x (c - q ^ 2 * s))) := by
  rw [← start]
  exact told (joint_self hH ω) (jointly_zero U0 ω) (jointly_moves Ut ω) q0 c0 law s0 from_start

/-- **With a good clock inside no question about the sizes of space and about the other contents shows that the state is a sum.** -/
theorem no_sum_shows {H : V →L[ℂ] V} (hH : adjoint H = H) {U : ℝ → V →L[ℂ] V} (U0 : U 0 = ContinuousLinearMap.id ℂ V) (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t)
    {r T c₀ c₁ s₀ u v ε : ℝ} (r0 : 0 < r) (c0 : 0 < c₀) (s0 : 0 < s₀) (sT : s₀ ≤ T) (uv : u ≤ v) (v1 : v ≤ c₁) {q : ι → ℝ} (q0 : ∀ i, 0 < q i) (diff : Function.Injective q) (far : ∀ i, c₀ + q i ^ 2 * T ≤ u) (cu : c₀ ≤ u)
    {x x₁ x₂ : ι → ℝ → V} (xc : ∀ i, Continuous (x₂ i)) (dx : ∀ i c, HasDerivAt (x i) (x₁ i c) c) (dx₁ : ∀ i c, HasDerivAt (x₁ i) (x₂ i c) c) (ε0 : 0 < ε) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d ≥ d₀, ∃ φ : ι → ℝ → ℝ → Both d V,
      (∀ i, ∀ s ∈ Icc 0 T, ∀ c ∈ Icc u v, φ i s c = jointly d U ω (age r (q i) s c) (set d (x i (c - q i ^ 2 * s)))) ∧
      (∀ κ : ℝ, ∃ Ψ G : ℝ → ℝ → Both d V, Timeless κ (calm r (joint d H ω)) T c₀ c₁ Ψ G ∧ (∀ s ∈ Icc 0 T, Ψ s c₀ = ∑ i, tale κ (q i) (φ i) s c₀) ∧ ∀ c ∈ Icc c₀ c₁, Ψ 0 c = ∑ i, tale κ (q i) (fun _ c => set d (x i c)) 0 c) ∧
      ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∀ Ψ G : ℝ → ℝ → Both d V, Timeless κ (calm r (joint d H ω)) T c₀ c₁ Ψ G →
        (∀ s ∈ Icc 0 T, Ψ s c₀ = ∑ i, tale κ (q i) (φ i) s c₀) → (∀ c ∈ Icc c₀ c₁, Ψ 0 c = ∑ i, tale κ (q i) (fun _ c => set d (x i c)) 0 c) →
        ∀ B : V →L[ℂ] V, ‖B‖ ≤ 1 → ∫ s in s₀..T, ∫ c in u..v, ‖⟪Ψ s c, (each fun _ : Fin d => B) (Ψ s c)⟫_ℂ - ∑ i, ⟪U (age r (q i) s c) (x i (c - q i ^ 2 * s)), B (U (age r (q i) s c) (x i (c - q i ^ 2 * s)))⟫_ℂ‖ ≤ ε := by
  have T0 : 0 < T := s0.trans_le sT
  have c01 : c₀ ≤ c₁ := cu.trans (uv.trans v1)
  obtain ⟨δ, M, δ0, δM, gap⟩ := stay_apart q0 diff r0 c0 s0 (v := v) far
  choose Y hY using fun i => (isCompact_Icc (a := c₀) (b := c₁)).exists_bound_of_continuousOn (continuous_iff_continuousAt.mpr fun c => (dx i c).continuousAt).continuousOn
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, |Y i| := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have place : ∀ i, ∀ s ∈ Icc 0 T, ∀ c ∈ Icc u v, c₀ ≤ c - q i ^ 2 * s ∧ c - q i ^ 2 * s ≤ c₁ := fun i s hs c hc => by
    have a : q i ^ 2 * s ≤ q i ^ 2 * T := mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)
    have b : 0 ≤ q i ^ 2 * s := mul_nonneg (sq_nonneg _) hs.1
    constructor <;> linarith [far i, hc.1, hc.2]
  have size : ∀ i, ∀ s ∈ Icc 0 T, ∀ c ∈ Icc u v, ‖U (age r (q i) s c) (x i (c - q i ^ 2 * s))‖ ≤ X := fun i s hs c hc => by
    rw [Dustroad.life_keeps hH U0 Ut, hX]
    exact (hY i _ (place i s hs c hc)).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |Y i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
  obtain ⟨K, hK⟩ : ∃ K, K = (T - s₀) * ((v - u) * ((Fintype.card ι : ℝ) ^ 2 * X ^ 2)) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by
    have : 0 ≤ T - s₀ := by linarith
    have : 0 ≤ v - u := by linarith
    rw [hK]
    positivity
  have η0 : 0 < ε / (2 * (K + 1)) := by positivity
  obtain ⟨ω, ω0, d₀, dp, good⟩ := good_clock δ0 δM η0
  refine ⟨ω, ω0, d₀, dp, fun d hd => ?_⟩
  have dpos : 0 < d := dp.trans_le hd
  have wi := Bodyinside.within r (joint_self hH ω : adjoint (joint d H ω) = joint d H ω) (K := 0) (map_zero _)
  rw [alone] at wi
  obtain ⟨φ, φw, start, law, ex, C, κ₀, C0, k1, all⟩ := finely (W := Both d V) wi T0 c0 c01 (fun i => (q0 i).ne') diff (ξ := fun i c => set d (x i c)) (ξ₁ := fun i c => set d (x₁ i c)) (ξ₂ := fun i c => set d (x₂ i c)) (fun i => set_cont (xc i))
    (fun i c => set_moves (dx i c)) fun i c => set_moves (dx₁ i c)
  have story : ∀ i, ∀ s ∈ Icc 0 T, ∀ c ∈ Icc u v, φ i s c = jointly d U ω (age r (q i) s c) (set d (x i (c - q i ^ 2 * s))) := fun i s hs c hc =>
    told_all hH U0 Ut (q0 i) c0 (start i) (law i) hs.1 (place i s hs c hc).1
  refine ⟨φ, story, ex, max κ₀ (2 * C / ε), k1.trans (le_max_left _ _), fun κ hκ Ψ G so e1 e2 B B1 => ?_⟩
  have κ0 : 0 < κ := one_pos.trans_le (k1.trans ((le_max_left _ _).trans hκ))
  have main := all κ ((le_max_left _ _).trans hκ) Ψ G so e1 e2 (each fun _ => B) s₀ T u v s0.le sT le_rfl cu uv v1
  have same : ∫ s in s₀..T, ∫ c in u..v, ‖⟪Ψ s c, (each fun _ : Fin d => B) (Ψ s c)⟫_ℂ - ∑ i, ⟪U (age r (q i) s c) (x i (c - q i ^ 2 * s)), B (U (age r (q i) s c) (x i (c - q i ^ 2 * s)))⟫_ℂ‖ =
      ∫ s in s₀..T, ∫ c in u..v, ‖⟪Ψ s c, (each fun _ : Fin d => B) (Ψ s c)⟫_ℂ - ∑ i, ⟪φ i s c, (each fun _ : Fin d => B) (φ i s c)⟫_ℂ‖ := by
    refine intervalIntegral.integral_congr fun s hs => intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le sT] at hs
    rw [uIcc_of_le uv] at hc
    have e : ∀ i, ⟪φ i s c, (each fun _ : Fin d => B) (φ i s c)⟫_ℂ = ⟪U (age r (q i) s c) (x i (c - q i ^ 2 * s)), B (U (age r (q i) s c) (x i (c - q i ^ 2 * s)))⟫_ℂ := fun i => by
      rw [story i s ⟨s0.le.trans hs.1, hs.2⟩ c hc]
      exact unseen dpos U B ω _ _
    simp only [e]
  rw [same]
  have small : ∫ s in s₀..T, ∫ c in u..v, common (each fun _ : Fin d => B) (fun i => φ i s c) ≤ ε / 2 := by
    refine (mono (f := fun s c => common (each fun _ : Fin d => B) (fun i => φ i s c)) (g := fun _ _ => (Fintype.card ι : ℝ) ^ 2 * (ε / (2 * (K + 1)) * X ^ 2)) (common_cont _ φw) continuous_const sT uv fun s hs c hc => ?_).trans ?_
    · have hs' : s ∈ Icc 0 T := ⟨s0.le.trans hs.1, hs.2⟩
      have e : (fun i => φ i s c) = fun i => jointly d U ω (age r (q i) s c) (set d (x i (c - q i ^ 2 * s))) := funext fun i => story i s hs' c hc
      beta_reduce
      rw [e]
      exact apart_by_clock B B1 X0 (fun i => size i s hs' c hc) η0.le fun i j ne => good d hd _ (gap i j ne s hs c hc).1 (gap i j ne s hs c hc).2
    · rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
      have e : (T - s₀) * ((v - u) * ((Fintype.card ι : ℝ) ^ 2 * (ε / (2 * (K + 1)) * X ^ 2))) = K / (K + 1) * (ε / 2) := by
        rw [hK]
        field_simp
      rw [e]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  have le : C * ‖(each fun _ : Fin d => B)‖ / κ ≤ ε / 2 := by
    have n : ‖(each fun _ : Fin d => B)‖ ≤ 1 := (each_norm B).trans B1
    have l := (le_max_right κ₀ (2 * C / ε)).trans hκ
    rw [div_le_iff₀ ε0] at l
    rw [div_le_iff₀ κ0]
    have := mul_le_of_le_one_right C0 n
    linarith
  linarith

#print axioms apart_by_clock
#print axioms told_all
#print axioms no_sum_shows
end Clockapart
