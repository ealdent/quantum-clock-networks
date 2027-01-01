import Solve
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- **The story of a content depends smoothly on the mass of the black hole.**

Inside a black hole without rotation the sphere shrinks. Let `s` count how far it has shrunk, and let `c = a ^ 2 * b`, where `b` is the radius of the sphere and `a` the scale along the tube. Along the lines `c = n + s` this is the known inside of a black hole, and `n` fixes the mass. Let the inside have a content with the states `W` and the energy `h s c`. The energy may depend on both sizes of space. It is bounded for each `s` and `c`.

In the black hole with the number `n` the content follows Schrödinger's equation with the energy `h s (n + s)`. Let `φ s c` be the state that the content has in the black hole that passes through `(s, c)`. Then `φ` obeys one equation on the whole plane,

`i (∂_s + ∂_c) φ = h φ`.

Let `h` and the start `ξ c` at `s = 0` have two continuous derivatives in `c`. Here it is shown that the equation then has a solution with this start (`there_is`). This `φ` has continuous derivatives in `s` and in `c`, and also the mixed second derivative, first in `c` and then in `s`, exists and is continuous. This holds for all real `s` and `c`. In the other direction, every solution with a continuous slope in `c` follows Schrödinger's equation along each line `c = n + s` (`along`), its norm does not change there if `h` is self-adjoint (`along_norm`), and nothing else follows this equation with the same start (`only_one`).

How it is shown. For each `n` the equation along the line is linear and has a solution (`Solve`). Formal differentiation in `n` gives linear equations for the derivatives. All of them together are again one linear equation, with values in pairs of pairs of states. A simple estimate for linear equations (`held`) shows that the solutions depend continuously on `n` (`joint`), and that the formal derivatives are the true ones (`slope`).

What this does not show. The energy is a bounded operator for each `s` and `c`. Energies without a bound are not included. The start and the energy are given, and nothing is said about how `φ` acts back on the sizes of space. -/
namespace Smoothstory
open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

section linear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A linear equation with a small disturbance keeps a small state small.** Let `y' = B y + r` with `‖B‖ ≤ M` from `0` to `T`. If `y 0` is not larger than `η` and `r` is smaller than `η`, then `y` is not larger than `η * exp ((M + 1) * s)`. -/
theorem held {B : ℝ → E →L[ℝ] E} {y r : ℝ → E} {T M η : ℝ} (hM : ∀ s ∈ Icc 0 T, ‖B s‖ ≤ M) (η0 : 0 < η) (hy : ∀ s, HasDerivAt y (B s (y s) + r s) s) (y0 : ‖y 0‖ ≤ η) (hr : ∀ s ∈ Icc 0 T, ‖r s‖ < η) : ∀ s ∈ Icc 0 T, ‖y s‖ ≤ η * Real.exp ((M + 1) * s) := by
  have d : ∀ s : ℝ, HasDerivAt (fun s : ℝ => η * Real.exp ((M + 1) * s)) (η * (Real.exp ((M + 1) * s) * (M + 1))) s := fun s => by
    have a : HasDerivAt (fun s : ℝ => (M + 1) * s) (M + 1) s := by simpa using (hasDerivAt_id s).const_mul (M + 1)
    exact a.exp.const_mul η
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f' := fun s => B s (y s) + r s) (fun s _ => (hy s).continuousAt.continuousWithinAt) (fun s _ => (hy s).hasDerivWithinAt) (by simpa using y0) d fun s hs e => ?_
  have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM s hs')
  have one : 1 ≤ Real.exp ((M + 1) * s) := Real.one_le_exp (mul_nonneg (by linarith) hs.1)
  have a : ‖B s (y s)‖ ≤ M * (η * Real.exp ((M + 1) * s)) := e ▸ (B s).le_of_opNorm_le (hM s hs') _
  have b := hr s hs'
  have c : η ≤ η * Real.exp ((M + 1) * s) := le_mul_of_one_le_right η0.le one
  calc ‖B s (y s) + r s‖ ≤ ‖B s (y s)‖ + ‖r s‖ := norm_add_le _ _
    _ < _ := by linarith

/-- The same in both directions of `s`. -/
theorem held_both {B : ℝ → E →L[ℝ] E} {y r : ℝ → E} {T M η : ℝ} (hM : ∀ s ∈ Icc (-T) T, ‖B s‖ ≤ M) (η0 : 0 < η) (hy : ∀ s, HasDerivAt y (B s (y s) + r s) s) (y0 : ‖y 0‖ ≤ η) (hr : ∀ s ∈ Icc (-T) T, ‖r s‖ < η) : ∀ s ∈ Icc (-T) T, ‖y s‖ ≤ η * Real.exp ((M + 1) * T) := by
  intro s hs
  have T0 : 0 ≤ T := by linarith [hs.1, hs.2]
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM s hs)
  have up : ∀ u ≤ T, η * Real.exp ((M + 1) * u) ≤ η * Real.exp ((M + 1) * T) := fun u hu => by gcongr
  rcases le_total 0 s with h | h
  · exact (held (fun u hu => hM u ⟨by linarith [hu.1], hu.2⟩) η0 hy y0 (fun u hu => hr u ⟨by linarith [hu.1], hu.2⟩) s ⟨h, hs.2⟩).trans (up s hs.2)
  · have k := held (B := fun u => -B (-u)) (y := fun u => y (-u)) (r := fun u => -r (-u)) (T := T) (M := M) (η := η) (fun u hu => by rw [norm_neg]; exact hM _ ⟨by linarith [hu.2], by linarith [hu.1]⟩) η0 (fun u => by
      refine ((hy (-u)).scomp u (hasDerivAt_neg u)).congr_deriv ?_
      simp only [neg_smul, one_smul, neg_apply]
      abel) (by simpa using y0) (fun u hu => by rw [norm_neg]; exact hr _ ⟨by linarith [hu.2], by linarith [hu.1]⟩) (-s) ⟨by linarith, by linarith [hs.1]⟩
    simp only [neg_neg] at k
    exact k.trans (up (-s) (by linarith [hs.1]))

variable {G : Type*} [NormedAddCommGroup G]

/-- What is continuous in two numbers changes little with the second one, for all values of the first one in a bounded stretch at once. -/
theorem even {F : ℝ → ℝ → G} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) (T n₀ : ℝ) {δ : ℝ} (δ0 : 0 < δ) : ∀ᶠ n in 𝓝 n₀, ∀ s ∈ Icc (-T) T, ‖F s n - F s n₀‖ < δ := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
  have c : Continuous fun z : ℝ × ℝ => ‖F z.2 z.1 - F z.2 n₀‖ := ((hF.comp (continuous_snd.prodMk continuous_fst)).sub (hF.comp (continuous_snd.prodMk continuous_const))).norm
  exact (c.tendsto (n₀, s)).eventually (Iio_mem_nhds (by simpa using δ0))

/-- What is continuous in two numbers has a bound that holds for all values of the first one in a bounded stretch and all values of the second one near a point. -/
theorem capped {F : ℝ → ℝ → G} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) (T n₀ : ℝ) : ∃ M, 0 ≤ M ∧ ∀ᶠ n in 𝓝 n₀, ∀ s ∈ Icc (-T) T, ‖F s n‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn (f := fun s => F s n₀) (hF.comp (continuous_id.prodMk continuous_const)).continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  filter_upwards [even hF T n₀ one_pos] with n hn s hs
  have a := norm_le_norm_add_norm_sub' (F s n) (F s n₀)
  linarith [hn s hs, hC s hs, le_max_left C 0]

variable [NormedSpace ℝ G]

/-- A bounded linear map takes slopes to slopes. -/
theorem through {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : G →L[ℝ] E') {g : ℝ → G} {g' : G} {n : ℝ} (hg : HasDerivAt g g' n) : HasDerivAt (fun n => L (g n)) (L g') n :=
  L.hasFDerivAt.comp_hasDerivAt n hg

/-- The slope of a pair is the pair of the slopes. -/
theorem both {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {g : ℝ → G} {k : ℝ → E'} {g' : G} {k' : E'} {n : ℝ} (hg : HasDerivAt g g' n) (hk : HasDerivAt k k' n) : HasDerivAt (fun n => (g n, k n)) (g', k') n := by
  have d := (HasFDerivAt.prodMk hg.hasFDerivAt hk.hasFDerivAt).hasDerivAt
  simpa using d

/-- If the slope stays near `v`, the function stays near the straight line with the slope `v`. -/
theorem near_line {g g' : ℝ → G} {n₀ ρ δ : ℝ} {v : G} (hg : ∀ n, HasDerivAt g (g' n) n) (hv : ∀ n ∈ Metric.ball n₀ ρ, ‖g' n - v‖ ≤ δ) {n : ℝ} (hn : n ∈ Metric.ball n₀ ρ) : ‖g n - g n₀ - (n - n₀) • v‖ ≤ δ * |n - n₀| := by
  have d : ∀ n, HasDerivAt (fun n => g n - n • v) (g' n - v) n := fun n => by
    simpa using (hg n).sub ((hasDerivAt_id n).smul_const v)
  have k := (convex_ball n₀ ρ).norm_image_sub_le_of_norm_hasDerivWithin_le (fun m _ => (d m).hasDerivWithinAt) hv (Metric.mem_ball_self (Metric.pos_of_mem_ball hn)) hn
  rw [Real.norm_eq_abs] at k
  convert k using 2
  rw [sub_smul]
  abel

/-- A function of two numbers, looked at along a curve `c = m s`. The slope in `c` has to be continuous in both numbers. -/
theorem curve {F Fs Fc : ℝ → ℝ → G} (ds : ∀ s c, HasDerivAt (fun s => F s c) (Fs s c) s) (dc : ∀ s c, HasDerivAt (F s) (Fc s c) c) (cc : Continuous fun p : ℝ × ℝ => Fc p.1 p.2) {m : ℝ → ℝ} {m' s : ℝ} (hm : HasDerivAt m m' s) : HasDerivAt (fun s => F s (m s)) (Fs s (m s) + m' • Fc s (m s)) s := by
  have rest : HasDerivAt (fun u => F u (m u) - F u (m s) - (m u - m s) • Fc s (m s)) 0 s := by
    have o : (fun u => F u (m u) - F u (m s) - (m u - m s) • Fc s (m s)) =o[𝓝 s] fun u => m u - m s := by
      rw [Asymptotics.isLittleO_iff]
      intro δ δ0
      have a : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, m s), ‖Fc p.1 p.2 - Fc s (m s)‖ < δ := by
        have c : Continuous fun p : ℝ × ℝ => ‖Fc p.1 p.2 - Fc s (m s)‖ := (cc.sub continuous_const).norm
        exact (c.tendsto (s, m s)).eventually (Iio_mem_nhds (by simpa using δ0))
      obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff_ball.mp a
      filter_upwards [Metric.ball_mem_nhds s ρ0, hm.continuousAt.eventually (Metric.ball_mem_nhds (m s) ρ0)] with u hu hmu
      exact near_line (dc u) (fun n hn => (hρ (u, n) (by rw [← ball_prod_same]; exact ⟨hu, hn⟩)).le) hmu
    rw [hasDerivAt_iff_isLittleO]
    simpa using o.trans_isBigO hm.isBigO_sub
  have line : HasDerivAt (fun u => (m u - m s) • Fc s (m s)) (m' • Fc s (m s)) s := (hm.sub_const (m s)).smul_const _
  refine ((rest.add line).add (ds s (m s))).congr_deriv (by rw [zero_add, add_comm]) |>.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  simp only [Pi.add_apply]
  abel

variable {B B₁ : ℝ → ℝ → E →L[ℝ] E} {y y₁ : ℝ → ℝ → E}

/-- **The solutions of a linear equation that depends on `n` are continuous in both numbers.** -/
theorem joint (cB : Continuous fun p : ℝ × ℝ => B p.1 p.2) (hy : ∀ s n, HasDerivAt (fun s => y s n) (B s n (y s n)) s) (c0 : Continuous (y 0)) : Continuous fun p : ℝ × ℝ => y p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, n₀⟩
  have cs : Continuous fun s => y s n₀ := continuous_iff_continuousAt.mpr fun s => (hy s n₀).continuousAt
  let T := |s₀| + 1
  obtain ⟨M, -, hM⟩ := capped cB T n₀
  have cr : Continuous fun p : ℝ × ℝ => B p.1 p.2 (y p.1 n₀) := cB.clm_apply (cs.comp continuous_fst)
  have inside : ∀ᶠ s in 𝓝 s₀, s ∈ Icc (-T) T := by
    filter_upwards [(continuous_abs.tendsto s₀).eventually (Iic_mem_nhds (by linarith : |s₀| < |s₀| + 1))] with s hs using abs_le.mp hs
  rw [Metric.continuousAt_iff']
  intro ε ε0
  have X0 := Real.exp_pos ((M + 1) * T)
  let η := ε / 2 / Real.exp ((M + 1) * T)
  have η0 : 0 < η := by positivity
  have near : ∀ᶠ n in 𝓝 n₀, ∀ s ∈ Icc (-T) T, ‖y s n - y s n₀‖ ≤ ε / 2 := by
    filter_upwards [hM, even (F := fun s n => B s n (y s n₀)) cr T n₀ η0, Metric.continuousAt_iff'.mp c0.continuousAt η η0] with n h1 h2 h3 s hs
    have k := held_both (B := fun s => B s n) (y := fun s => y s n - y s n₀) (r := fun s => B s n (y s n₀) - B s n₀ (y s n₀)) h1 η0 (fun s => ((hy s n).sub (hy s n₀)).congr_deriv (by simp only [map_sub]; abel)) (by rw [← dist_eq_norm]; exact h3.le) h2 s hs
    rwa [div_mul_cancel₀ _ X0.ne'] at k
  rw [nhds_prod_eq]
  filter_upwards [(inside.and (Metric.continuousAt_iff'.mp cs.continuousAt (ε / 2) (half_pos ε0))).prod_mk near] with p hp
  have a := hp.2 p.1 hp.1.1
  have b := hp.1.2
  rw [← dist_eq_norm] at a
  linarith [dist_triangle (y p.1 p.2) (y p.1 n₀) (y s₀ n₀)]

/-- **The formal derivative in `n` is the true one.** Let `y` solve `y' = B y` for each `n`, and let `y₁` solve the equation that one gets by formal differentiation, `y₁' = B₁ y + B y₁`. If `y₁` is the slope of `y` in `n` at `s = 0`, it is so for all `s`. -/
theorem slope (cB : Continuous fun p : ℝ × ℝ => B p.1 p.2) (cB₁ : Continuous fun p : ℝ × ℝ => B₁ p.1 p.2) (dB : ∀ s n, HasDerivAt (B s) (B₁ s n) n) (hy : ∀ s n, HasDerivAt (fun s => y s n) (B s n (y s n)) s) (hy₁ : ∀ s n, HasDerivAt (fun s => y₁ s n) (B₁ s n (y s n) + B s n (y₁ s n)) s) (start : ∀ n, HasDerivAt (y 0) (y₁ 0 n) n) (s n₀ : ℝ) : HasDerivAt (y s) (y₁ s n₀) n₀ := by
  let T := |s|
  have hs : s ∈ Icc (-T) T := abs_le.mp le_rfl
  obtain ⟨M, -, hM⟩ := capped cB T n₀
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn (f := fun s => y s n₀) fun s _ => (hy s n₀).continuousAt.continuousWithinAt
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn (f := fun s => y₁ s n₀) fun s _ => (hy₁ s n₀).continuousAt.continuousWithinAt
  have K0 := (norm_nonneg _).trans (hK s hs)
  have L0 := (norm_nonneg _).trans (hL s hs)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε ε0
  have X0 := Real.exp_pos ((M + 1) * T)
  let η := ε / Real.exp ((M + 1) * T)
  have η0 : 0 < η := by positivity
  let δ := η / (K + L + 1)
  have δ0 : 0 < δ := by positivity
  have δη : δ * (K + L) < η := by
    have : δ * (K + L + 1) = η := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff_ball.mp (even cB₁ T n₀ δ0)
  have st := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp (start n₀)) η0
  filter_upwards [hM, even cB T n₀ δ0, Metric.ball_mem_nhds n₀ ρ0, st] with n h1 h2 h3 h4
  rcases eq_or_ne n n₀ with rfl | ne
  · simp
  have p : 0 < |n - n₀| := abs_pos.mpr (sub_ne_zero.mpr ne)
  rw [Real.norm_eq_abs] at h4 ⊢
  have k := held_both (B := fun s => B s n) (y := fun s => y s n - y s n₀ - (n - n₀) • y₁ s n₀) (r := fun s => (B s n - B s n₀ - (n - n₀) • B₁ s n₀) (y s n₀) + (n - n₀) • (B s n - B s n₀) (y₁ s n₀)) h1 (mul_pos η0 p) (fun s => by
    refine (((hy s n).sub (hy s n₀)).sub ((hy₁ s n₀).const_smul (n - n₀))).congr_deriv ?_
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_sub, smul_add]
    abel) h4 (fun s hs => by
    have a := ContinuousLinearMap.le_of_opNorm_le_of_le _ (near_line (dB s) (fun m hm => (hρ m hm s hs).le) h3) (hK s hs)
    have b := ContinuousLinearMap.le_of_opNorm_le_of_le _ (h2 s hs).le (hL s hs)
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ δ * |n - n₀| * K + |n - n₀| * (δ * L) := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
      _ = δ * (K + L) * |n - n₀| := by ring
      _ < η * |n - n₀| := by gcongr) s hs
  have e : η * Real.exp ((M + 1) * T) = ε := div_mul_cancel₀ _ X0.ne'
  calc _ ≤ _ := k
    _ = η * Real.exp ((M + 1) * T) * |n - n₀| := by ring
    _ = _ := by rw [e]

/-- A linear law and its slope, as one law for pairs: `(x, x₁)` goes to `(P x, Q x + P x₁)`. -/
noncomputable def pair : (E →L[ℝ] E) × (E →L[ℝ] E) →L[ℝ] (E × E →L[ℝ] E × E) :=
  LinearMap.mkContinuous
    { toFun := fun p => (p.1.comp (fst ℝ E E)).prod (p.2.comp (fst ℝ E E) + p.1.comp (snd ℝ E E))
      map_add' := fun p q => by ext x <;> simp [add_add_add_comm]
      map_smul' := fun a p => by ext x <;> simp }
    2 fun p => by
      refine opNorm_le_bound _ (by positivity) fun x => ?_
      have a := p.1.le_of_opNorm_le_of_le (norm_fst_le p) (norm_fst_le x)
      have b := p.2.le_of_opNorm_le_of_le (norm_snd_le p) (norm_fst_le x)
      have c := p.1.le_of_opNorm_le_of_le (norm_fst_le p) (norm_snd_le x)
      have pos : 0 ≤ ‖p‖ * ‖x‖ := by positivity
      refine max_le ?_ ?_
      · show ‖p.1 x.1‖ ≤ _
        linarith
      · show ‖p.2 x.1 + p.1 x.2‖ ≤ _
        linarith [norm_add_le (p.2 x.1) (p.1 x.2)]

/-- What `pair` does with a pair of states. -/
theorem pair_apply (P Q : E →L[ℝ] E) (x : E × E) : pair (P, Q) x = (P x.1, Q x.1 + P x.2) := rfl

/-- **A linear equation that depends twice smoothly on `n` has solutions that depend twice smoothly on `n`.** The first derivative `y₁` in `n` also has a derivative in `s`, which is the formal one. -/
theorem smooth [CompleteSpace E] {B₂ : ℝ → ℝ → E →L[ℝ] E} (cB : Continuous fun p : ℝ × ℝ => B p.1 p.2) (cB₁ : Continuous fun p : ℝ × ℝ => B₁ p.1 p.2) (cB₂ : Continuous fun p : ℝ × ℝ => B₂ p.1 p.2) (dB : ∀ s n, HasDerivAt (B s) (B₁ s n) n) (dB₁ : ∀ s n, HasDerivAt (B₁ s) (B₂ s n) n)
    {f f₁ f₂ : ℝ → E} (cf₂ : Continuous f₂) (df : ∀ n, HasDerivAt f (f₁ n) n) (df₁ : ∀ n, HasDerivAt f₁ (f₂ n) n) :
    ∃ y y₁ y₂ : ℝ → ℝ → E, (Continuous fun p : ℝ × ℝ => y p.1 p.2) ∧ (Continuous fun p : ℝ × ℝ => y₁ p.1 p.2) ∧ (Continuous fun p : ℝ × ℝ => y₂ p.1 p.2) ∧
      (∀ s n, HasDerivAt (fun s => y s n) (B s n (y s n)) s) ∧ (∀ s n, HasDerivAt (fun s => y₁ s n) (B₁ s n (y s n) + B s n (y₁ s n)) s) ∧
      (∀ s n, HasDerivAt (y s) (y₁ s n) n) ∧ (∀ s n, HasDerivAt (y₁ s) (y₂ s n) n) ∧ ∀ n, y 0 n = f n := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun n => (df n).continuousAt
  have cf₁ : Continuous f₁ := continuous_iff_continuousAt.mpr fun n => (df₁ n).continuousAt
  let D : ℝ → ℝ → E × E →L[ℝ] E × E := fun s n => pair (B s n, B₁ s n)
  let D₁ : ℝ → ℝ → E × E →L[ℝ] E × E := fun s n => pair (B₁ s n, B₂ s n)
  have cD : Continuous fun p : ℝ × ℝ => D p.1 p.2 := pair.continuous.comp (cB.prodMk cB₁)
  have cD₁ : Continuous fun p : ℝ × ℝ => D₁ p.1 p.2 := pair.continuous.comp (cB₁.prodMk cB₂)
  have dD : ∀ s n, HasDerivAt (D s) (D₁ s n) n := fun s n => through pair (both (dB s n) (dB₁ s n))
  have cDD : Continuous fun p : ℝ × ℝ => pair (D p.1 p.2, D₁ p.1 p.2) := pair.continuous.comp (cD.prodMk cD₁)
  choose q q0 hq using fun n => Solve.exists_start (A := fun s => pair (D s n, D₁ s n)) (fun u => (cDD.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const) ((f n, f₁ n), (f₁ n, f₂ n))
  have cq : Continuous fun p : ℝ × ℝ => q p.2 p.1 := joint (y := fun s n => q n s) (B := fun s n => pair (D s n, D₁ s n)) cDD (fun s n => hq n s) (by
    simp only [q0]
    exact (cf.prodMk cf₁).prodMk (cf₁.prodMk cf₂))
  have h1 : ∀ s n, HasDerivAt (fun s => (q n s).1) (D s n (q n s).1) s := fun s n => through (fst ℝ _ _) (hq n s)
  have h2 : ∀ s n, HasDerivAt (fun s => (q n s).2) (D₁ s n (q n s).1 + D s n (q n s).2) s := fun s n => through (snd ℝ _ _) (hq n s)
  have h3 : ∀ s n, HasDerivAt (fun n => (q n s).1) (q n s).2 n := slope (y := fun s n => (q n s).1) (y₁ := fun s n => (q n s).2) cD cD₁ dD h1 h2 fun n => by
    simp only [q0]
    exact both (df n) (df₁ n)
  have k0 : ∀ s n, HasDerivAt (fun s => (q n s).1.1) (B s n (q n s).1.1) s := fun s n => through (fst ℝ _ _) (h1 s n)
  have k1 : ∀ s n, HasDerivAt (fun s => (q n s).1.2) (B₁ s n (q n s).1.1 + B s n (q n s).1.2) s := fun s n => through (snd ℝ _ _) (h1 s n)
  exact ⟨fun s n => (q n s).1.1, fun s n => (q n s).1.2, fun s n => (q n s).2.2, cq.fst.fst, cq.fst.snd, cq.snd.snd, k0, k1,
    slope (y := fun s n => (q n s).1.1) (y₁ := fun s n => (q n s).1.2) cB cB₁ dB k0 k1 fun n => by
      simp only [q0]
      exact df n, fun s n => through (snd ℝ _ _) (h3 s n), fun n => by simp only [q0]⟩

end linear

section story
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {h h₁ h₂ : ℝ → ℝ → W →L[ℂ] W} {ξ ξ₁ ξ₂ : ℝ → W}

/-- The energy `H` as the law `- i H` over the real numbers. -/
noncomputable def drive : (W →L[ℂ] W) →L[ℝ] (W →L[ℝ] W) := (restrictScalarsL ℂ W W ℝ ℝ).comp ((-Complex.I) • ContinuousLinearMap.id ℝ (W →L[ℂ] W))

/-- What `drive` does with a state. -/
theorem drive_apply (H : W →L[ℂ] W) (w : W) : drive H w = -Complex.I • H w := rfl

/-- **The equation `i (∂_s + ∂_c) φ = h φ` has a solution for every smooth start, and the solution is smooth in the mass of the black hole.** The energy `h s c` of the content is bounded for each `s` and `c` and has two continuous derivatives in `c`, and so has the start `ξ`. Then there is `φ` on the whole plane with the start `ξ` at `s = 0`. Its slopes `φc` and `φs` in both directions and the mixed second derivative `φcs` exist everywhere and are continuous in `(s, c)`. -/
theorem there_is [CompleteSpace W] (ch : Continuous fun p : ℝ × ℝ => h p.1 p.2) (ch₁ : Continuous fun p : ℝ × ℝ => h₁ p.1 p.2) (ch₂ : Continuous fun p : ℝ × ℝ => h₂ p.1 p.2)
    (dh : ∀ s c, HasDerivAt (h s) (h₁ s c) c) (dh₁ : ∀ s c, HasDerivAt (h₁ s) (h₂ s c) c)
    (cξ₂ : Continuous ξ₂) (dξ : ∀ c, HasDerivAt ξ (ξ₁ c) c) (dξ₁ : ∀ c, HasDerivAt ξ₁ (ξ₂ c) c) :
    ∃ φ φc φs φcs : ℝ → ℝ → W,
      (Continuous fun p : ℝ × ℝ => φ p.1 p.2) ∧ (Continuous fun p : ℝ × ℝ => φc p.1 p.2) ∧ (Continuous fun p : ℝ × ℝ => φs p.1 p.2) ∧ (Continuous fun p : ℝ × ℝ => φcs p.1 p.2) ∧
      (∀ s c, HasDerivAt (φ s) (φc s c) c) ∧
      (∀ s c, HasDerivAt (fun s => φ s c) (φs s c) s) ∧
      (∀ s c, HasDerivAt (fun s => φc s c) (φcs s c) s) ∧
      (∀ s c, φs s c + φc s c = -Complex.I • h s c (φ s c)) ∧
      ∀ c, φ 0 c = ξ c := by
  have tilt : Continuous fun p : ℝ × ℝ => (p.1, p.2 + p.1) := continuous_fst.prodMk (continuous_snd.add continuous_fst)
  have back : Continuous fun p : ℝ × ℝ => (p.1, p.2 - p.1) := continuous_fst.prodMk (continuous_snd.sub continuous_fst)
  obtain ⟨y, y₁, y₂, cy, cy₁, cy₂, sy, sy₁, ny, ny₁, y0⟩ := smooth (B := fun s n => drive (h s (n + s))) (B₁ := fun s n => drive (h₁ s (n + s))) (B₂ := fun s n => drive (h₂ s (n + s)))
    (drive.continuous.comp (ch.comp tilt)) (drive.continuous.comp (ch₁.comp tilt)) (drive.continuous.comp (ch₂.comp tilt))
    (fun s n => through drive ((dh s (n + s)).comp_add_const n s)) (fun s n => through drive ((dh₁ s (n + s)).comp_add_const n s)) cξ₂ dξ dξ₁
  have cφ := cy.comp back
  have cφc := cy₁.comp back
  have down : ∀ s c : ℝ, HasDerivAt (fun s => c - s) (-1) s := fun s c => by simpa using (hasDerivAt_id s).const_sub c
  refine ⟨fun s c => y s (c - s), fun s c => y₁ s (c - s), fun s c => -Complex.I • h s c (y s (c - s)) - y₁ s (c - s),
    fun s c => -Complex.I • h₁ s c (y s (c - s)) + -Complex.I • h s c (y₁ s (c - s)) - y₂ s (c - s), cφ, cφc, ((ch.clm_apply cφ).const_smul _).sub cφc,
    (((ch₁.clm_apply cφ).const_smul _).add ((ch.clm_apply cφc).const_smul _)).sub (cy₂.comp back), fun s c => (ny s (c - s)).comp_sub_const c s, fun s c => ?_, fun s c => ?_, fun s c => sub_add_cancel _ _, fun c => by simp only [sub_zero, y0]⟩
  · refine (curve sy ny cy₁ (down s c)).congr_deriv ?_
    rw [drive_apply, sub_add_cancel, neg_one_smul, ← sub_eq_add_neg]
  · refine (curve sy₁ ny₁ cy₂ (down s c)).congr_deriv ?_
    rw [drive_apply, drive_apply, sub_add_cancel, neg_one_smul, ← sub_eq_add_neg]

/-- **Along each line `c = n + s` every solution follows Schrödinger's equation.** The slope of the solution in `c` has to be continuous. The line `n` is the inside of one black hole, and there the content has the energy `h s (n + s)` and the start `ξ n`. -/
theorem along {φ φc φs : ℝ → ℝ → W} (cφc : Continuous fun p : ℝ × ℝ => φc p.1 p.2) (dc : ∀ s c, HasDerivAt (φ s) (φc s c) c) (ds : ∀ s c, HasDerivAt (fun s => φ s c) (φs s c) s)
    (law : ∀ s c, φs s c + φc s c = -Complex.I • h s c (φ s c)) (start : ∀ c, φ 0 c = ξ c) (n : ℝ) :
    (∀ s, HasDerivAt (fun s => φ s (n + s)) (-Complex.I • h s (n + s) (φ s (n + s))) s) ∧ φ 0 (n + 0) = ξ n :=
  ⟨fun s => (curve ds dc cφc ((hasDerivAt_id s).const_add n)).congr_deriv (by rw [one_smul]; exact law s (n + s)), by rw [add_zero, start]⟩

/-- **The story in one black hole is unique.** Two curves that follow Schrödinger's equation along the line `c = n + s` and have the same start are equal for all `s`. The energy does not have to be self-adjoint for this. -/
theorem only_one (ch : Continuous fun p : ℝ × ℝ => h p.1 p.2) (n : ℝ) {y z : ℝ → W} (hy : ∀ s, HasDerivAt y (-Complex.I • h s (n + s) (y s)) s) (hz : ∀ s, HasDerivAt z (-Complex.I • h s (n + s) (z s)) s) (start : y 0 = z 0) : y = z := by
  funext s
  have cB : Continuous fun s => drive (h s (n + s)) := drive.continuous.comp (ch.comp (continuous_id.prodMk (continuous_const.add continuous_id)))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -|s|) (b := |s|)).exists_bound_of_continuousOn cB.continuousOn
  have X0 := Real.exp_pos ((M + 1) * |s|)
  have small : ‖y s - z s‖ ≤ 0 := le_of_forall_pos_le_add fun ε ε0 => by
    have k := held_both (B := fun s => drive (h s (n + s))) (y := fun s => y s - z s) (r := fun _ => 0) hM (div_pos ε0 X0) (fun s => ((hy s).sub (hz s)).congr_deriv (by rw [drive_apply, map_sub, smul_sub, add_zero])) (by simpa [start] using (div_pos ε0 X0).le) (fun s _ => by simpa using div_pos ε0 X0) s (abs_le.mp le_rfl)
    rw [div_mul_cancel₀ _ X0.ne'] at k
    simpa using k
  exact sub_eq_zero.mp (norm_le_zero_iff.mp small)

end story

section norm
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {h : ℝ → ℝ → W →L[ℂ] W} {ξ : ℝ → W}

/-- **The norm does not change.** If the energy is self-adjoint everywhere, every solution keeps its norm along each line `c = n + s`. It is the norm of the start `ξ n`. -/
theorem along_norm (sym : ∀ s c, adjoint (h s c) = h s c) {φ φc φs : ℝ → ℝ → W} (cφc : Continuous fun p : ℝ × ℝ => φc p.1 p.2) (dc : ∀ s c, HasDerivAt (φ s) (φc s c) c) (ds : ∀ s c, HasDerivAt (fun s => φ s c) (φs s c) s)
    (law : ∀ s c, φs s c + φc s c = -Complex.I • h s c (φ s c)) (start : ∀ c, φ 0 c = ξ c) (n s : ℝ) : ‖φ s (n + s)‖ = ‖ξ n‖ := by
  obtain ⟨moves, first⟩ := along cφc dc ds law start n
  have d : ∀ s, HasDerivAt (fun s => ⟪φ s (n + s), φ s (n + s)⟫_ℂ) 0 s := fun s => by
    refine ((moves s).inner ℂ (moves s)).congr_deriv ?_
    have e : ⟪h s (n + s) (φ s (n + s)), φ s (n + s)⟫_ℂ = ⟪φ s (n + s), h s (n + s) (φ s (n + s))⟫_ℂ := by
      rw [← adjoint_inner_right, sym]
    rw [inner_smul_right, inner_smul_left, e, map_neg, Complex.conj_I]
    ring
  have k := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) s 0
  simp only [first] at k
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at k
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast k)

end norm

#print axioms held
#print axioms held_both
#print axioms even
#print axioms capped
#print axioms through
#print axioms both
#print axioms near_line
#print axioms curve
#print axioms joint
#print axioms slope
#print axioms pair_apply
#print axioms smooth
#print axioms drive_apply
#print axioms there_is
#print axioms along
#print axioms only_one
#print axioms along_norm
end Smoothstory
