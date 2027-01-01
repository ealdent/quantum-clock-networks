import Neighbours
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

/- What comes back has no energy on average. A small slide of space, by an amount that shrinks as the time grows, changes the clock rates a little and the state hardly at all. Over the whole time the small change of the rates adds up to the average energy at the places where the rates vary. If the state comes back, this average must be zero. Nothing is asked of the signs of the energies, nor of what the motions for different rates do to each other. -/
namespace Evened
open Typical Bare Beats Generate Solved Filter Stretched Charts Set Uneven Neighbours
open scoped InnerProductSpace Topology ContDiff NNReal

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [T2Space X] {n : WithTop ℕ∞} {P : Set (OpenPartialHomeomorph X E)}
  {V : (X → ℝ) → ℝ → J →ₗᵢ[ℂ] J} {U : (X ≃ₜ X) → J →ₗᵢ[ℂ] J} {D : Submodule ℂ J} {H : (X → ℝ) → D →ₗ[ℂ] J}

/-- The state `x` after the time `t` on clocks with the rates `N`. -/
def later (w : Theory P n V U D H) {N : X → ℝ} (hN : Rates P n N) (x : D) (t : ℝ) : D := ⟨V N t (x : J), w.stays hN t x⟩

/-- The mean energy for the rates `g`, after the time `t` on clocks with the rates `N`. -/
noncomputable def mean (w : Theory P n V U D H) {N : X → ℝ} (hN : Rates P n N) (x : D) (g : X → ℝ) (t : ℝ) : ℝ := (⟪(later w hN x t : J), H g (later w hN x t)⟫_ℂ).re

/-- The average of the mean energy over the times from `0` to `s`. -/
noncomputable def average (w : Theory P n V U D H) {N : X → ℝ} (hN : Rates P n N) (x : D) (g : X → ℝ) (s : ℝ) : ℝ := s⁻¹ * ∫ t in (0 : ℝ)..s, mean w hN x g t

/-- The energy operator for the rates `g` stays bounded on the state `x` for all times. -/
def Bounded (w : Theory P n V U D H) {N : X → ℝ} (hN : Rates P n N) (x : D) (g : X → ℝ) : Prop := ∃ C : ℝ, ∀ t, ‖H g (later w hN x t)‖ ≤ C

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- How two motions of the same state, on clocks that differ by `r g`, drift apart. -/
theorem drift (w : Theory P n V U D H) {N g : X → ℝ} (hN : Rates P n N) (hg : Smooth P n g) {r : ℝ} (hM : Rates P n (N + r • g)) (z x : D) (t : ℝ) :
    HasDerivAt (fun t => ⟪V (N + r • g) t (z : J), V N t (x : J)⟫_ℂ) (Complex.I * ((r : ℂ) * ⟪(later w hM z t : J), H g (later w hN x t)⟫_ℂ)) t := by
  have e : ⟪H (N + r • g) (later w hM z t), (later w hN x t : J)⟫_ℂ = ⟪(later w hM z t : J), H N (later w hN x t)⟫_ℂ + (r : ℂ) * ⟪(later w hM z t : J), H g (later w hN x t)⟫_ℂ := by
    rw [← w.symm hM, w.sum hN.1 hg, inner_add_right, inner_smul_right]
  refine ((w.flow hM z t).inner ℂ (w.flow hN x t)).congr_deriv ?_
  show ⟪(later w hM z t : J), -Complex.I • H N (later w hN x t)⟫_ℂ + ⟪-Complex.I • H (N + r • g) (later w hM z t), (later w hN x t : J)⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right, e, map_neg, Complex.conj_I]; ring

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- They drift apart no faster than the bound on the energy operator allows. -/
theorem close (w : Theory P n V U D H) {N g : X → ℝ} (hN : Rates P n N) (hg : Smooth P n g) {r : ℝ} (hM : Rates P n (N + r • g)) (x : D) {C : ℝ} (hC : ∀ t, ‖H g (later w hN x t)‖ ≤ C) (t : ℝ) : ‖V (N + r • g) t (x : J) - V N t (x : J)‖ ≤ |r| * C * |t| := by
  set y : D := later w hM x t - later w hN x t with hy
  have ye : (y : J) = V (N + r • g) t (x : J) - V N t (x : J) := rfl
  set z : D := later w hM y (-t) with hz
  have zt : V (N + r • g) t (z : J) = y := by
    show V (N + r • g) t (V (N + r • g) (-t) (y : J)) = y
    rw [← (w.motion hM).add, add_neg_cancel, (w.motion hM).none]
  have nz : ‖(z : J)‖ = ‖(y : J)‖ := (V _ _).norm_map _
  have b := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := |r| * C * ‖(y : J)‖) (fun u _ => (drift w hN hg hM z x u).hasDerivWithinAt) (fun u _ => by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (abs_nonneg r)
    rw [show ‖(later w hM z u : J)‖ = ‖(y : J)‖ from ((V _ _).norm_map _).trans nz, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC u) (norm_nonneg _)) (mem_univ (0 : ℝ)) (mem_univ t)
  have e : ⟪V (N + r • g) t (z : J), V N t (x : J)⟫_ℂ - ⟪V (N + r • g) 0 (z : J), V N 0 (x : J)⟫_ℂ = -⟪(y : J), (y : J)⟫_ℂ := by
    have : ⟪V (N + r • g) 0 (z : J), V N 0 (x : J)⟫_ℂ = ⟪(y : J), V (N + r • g) t (x : J)⟫_ℂ := by
      rw [(w.motion hM).none, (w.motion hN).none, ← zt, (V (N + r • g) t).inner_map_map]
    rw [this, zt, ← inner_sub_right, ← inner_neg_right, ye, neg_sub]
  rw [e, norm_neg, inner_self_eq_norm_sq_to_K, norm_pow, sub_zero, Real.norm_eq_abs] at b
  have b : ‖(y : J)‖ * ‖(y : J)‖ ≤ |r| * C * |t| * ‖(y : J)‖ := by
    simp only [Complex.coe_algebraMap, Complex.norm_real, norm_norm] at b
    nlinarith
  rw [← ye]
  rcases (norm_nonneg (y : J)).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (mul_nonneg (abs_nonneg r) ((norm_nonneg _).trans (hC 0))) (abs_nonneg t)
  · exact le_of_mul_le_mul_right b h

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- The mean energy depends continuously on the time. -/
theorem mean_cont (w : Theory P n V U D H) {N g : X → ℝ} (hN : Rates P n N) (hg : Smooth P n g) {r : ℝ} (r0 : r ≠ 0) (hM : Rates P n (N + r • g)) (x : D) (hb : Bounded w hN x g) : Continuous (mean w hN x g) := by
  obtain ⟨C, hC⟩ := hb
  have sy : ∀ d d' : D, ⟪(d : J), H g d'⟫_ℂ = ⟪H g d, (d' : J)⟫_ℂ := fun d d' => by
    have h := w.symm hM d d'
    rw [w.sum hN.1 hg, w.sum hN.1 hg, inner_add_right, inner_add_left, w.symm hN, inner_smul_right, inner_smul_left, Complex.conj_ofReal] at h
    exact mul_left_cancel₀ (by exact_mod_cast r0) (add_left_cancel h)
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have cx : Tendsto (fun t => V N t (x : J)) (𝓝 u) (𝓝 (V N u (x : J))) := ((w.motion hN).cont (x : J)).continuousAt
  have a : Tendsto (fun t => ⟪(later w hN x t : J) - later w hN x u, H g (later w hN x t)⟫_ℂ) (𝓝 u) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t => ‖V N t (x : J) - V N u (x : J)‖ * C) (fun t => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _))) ?_
    have := (tendsto_iff_norm_sub_tendsto_zero.mp cx).mul_const C
    rwa [zero_mul] at this
  have b : Tendsto (fun t => ⟪H g (later w hN x u), (later w hN x t : J)⟫_ℂ) (𝓝 u) (𝓝 ⟪H g (later w hN x u), (later w hN x u : J)⟫_ℂ) := tendsto_const_nhds.inner cx
  have c := a.add b
  rw [zero_add, ← sy] at c
  refine (Complex.continuous_re.continuousAt.tendsto.comp c).congr fun t => ?_
  show (⟪(later w hN x t : J) - later w hN x u, H g (later w hN x t)⟫_ℂ + ⟪H g (later w hN x u), (later w hN x t : J)⟫_ℂ).re = _
  rw [← sy, inner_sub_left, sub_add_cancel]; rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X] in
theorem real (x : D) : (⟪(x : J), (x : J)⟫_ℂ).im = 0 := by
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; exact Complex.ofReal_im _

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- **The drift is the average energy**, up to a term of second order. -/
theorem second (w : Theory P n V U D H) {N g : X → ℝ} (hN : Rates P n N) (hg : Smooth P n g) {r : ℝ} (r0 : r ≠ 0) (hM : Rates P n (N + r • g)) (x : D) {C : ℝ} (hC : ∀ t, ‖H g (later w hN x t)‖ ≤ C) (t : ℝ) :
    |(⟪V (N + r • g) t (x : J), V N t (x : J)⟫_ℂ).im - r * ∫ u in (0 : ℝ)..t, mean w hN x g u| ≤ (|r| * |t| * C) ^ 2 := by
  have c := mean_cont w hN hg r0 hM x ⟨C, hC⟩
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have d : ∀ u, HasDerivAt (fun u => (⟪V (N + r • g) u (x : J), V N u (x : J)⟫_ℂ).im - r * ∫ v in (0 : ℝ)..u, mean w hN x g v) (r * (⟪(later w hM x u : J) - later w hN x u, H g (later w hN x u)⟫_ℂ).re) u := fun u => by
    have a := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (drift w hN hg hM x x u)
    have b := (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 u) (c.stronglyMeasurableAtFilter _ _) c.continuousAt).const_mul r
    refine (a.sub b).congr_deriv ?_
    show (Complex.I * ((r : ℂ) * _)).im - r * mean w hN x g u = _
    rw [Complex.I_mul_im, Complex.re_ofReal_mul, inner_sub_left, Complex.sub_re]; unfold mean; ring
  have b := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := |r| * (|r| * C * |t| * C)) (fun u _ => (d u).hasDerivWithinAt) (fun u hu => by
    rw [norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)) (abs_nonneg r)
    refine mul_le_mul ((close w hN hg hM x hC u).trans ?_) (hC u) (norm_nonneg _) (by positivity)
    have : |u| ≤ |t| := by have := abs_sub_left_of_mem_uIcc hu; rwa [sub_zero, sub_zero] at this
    gcongr) left_mem_uIcc right_mem_uIcc
  rw [(w.motion hM).none, (w.motion hN).none, intervalIntegral.integral_same, mul_zero, sub_zero, sub_zero, real x] at b
  refine (le_trans (le_of_eq ?_) b).trans (le_of_eq ?_)
  · rw [sub_zero, Real.norm_eq_abs]
  · rw [Real.norm_eq_abs]; ring

/-- The rates `g` are what small slides of space add to the rates `N`. -/
def Adds (P : Set (OpenPartialHomeomorph X E)) (n : WithTop ℕ∞) (N g : X → ℝ) : Prop := Smooth P n g ∧ ∃ φ : ℝ → X ≃ₜ X, Path P n φ ∧ ∀ᶠ r in 𝓝 (0 : ℝ), N ∘ φ r = N + r • g

omit [FiniteDimensional ℝ E] [T2Space X] in
theorem Adds.rates {N g : X → ℝ} (h : Adds P n N g) (hN : Rates P n N) : ∀ᶠ r in 𝓝 (0 : ℝ), Rates P n (N + r • g) := by
  obtain ⟨hg, φ, -, hφ⟩ := h
  filter_upwards [hφ] with r hr
  exact ⟨smooth_add hN.1 (smooth_smul hg r), fun p => by rw [← hr]; exact hN.2 _⟩

omit [FiniteDimensional ℝ E] [T2Space X] in
theorem Adds.cont (w : Theory P n V U D H) {N g : X → ℝ} (h : Adds P n N g) (hN : Rates P n N) (x : D) (hb : Bounded w hN x g) : Continuous (mean w hN x g) := by
  obtain ⟨r, hr, r0⟩ := (((h.rates hN).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[≠] (0 : ℝ), r ∈ ({0}ᶜ : Set ℝ))).exists
  exact mean_cont w hN h.1 r0 hr x hb

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- **What comes back has no energy on average**, for all rates that small slides of space add to the rates of the clocks. The energies may have any sign, the places may act on each other in any way, and the times may be as rare as one likes. -/
theorem vanishes (w : Theory P n V U D H) {N g : X → ℝ} (hN : Rates P n N) (h : Adds P n N g) (x : D) (hb : Bounded w hN x g) {s : ℕ → ℝ} (inf : Tendsto (fun k => |s k|) atTop atTop) (back : (x : J) ∈ AllOrNone.Along (V N) s) : Tendsto (fun k => average w hN x g (s k)) atTop (𝓝 0) := by
  have back : Tendsto (fun k => V N (s k) (x : J)) atTop (𝓝 x) := back
  have hR := h.rates hN
  obtain ⟨hg, φ, path, hφ⟩ := h
  obtain ⟨C, hC⟩ := hb
  refine Metric.tendsto_nhds.mpr fun ε ε0 => ?_
  obtain ⟨b, b0, hb⟩ : ∃ b > 0, b * (1 + C ^ 2) < ε := ⟨ε / (2 * (1 + C ^ 2)), by positivity, by field_simp; linarith⟩
  have rate : Tendsto (fun k => b / |s k|) atTop (𝓝 0) := tendsto_const_nhds.div_atTop inf
  -- Under the clocks that are slightly changed the state comes back as well.
  have back' : Tendsto (fun k => V (N + (b / |s k|) • g) (s k) (x : J)) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have a := (tendsto_iff_norm_sub_tendsto_zero.mp (w.back path x)).comp rate
    have c := (a.add a).add (tendsto_iff_norm_sub_tendsto_zero.mp back)
    rw [add_zero, add_zero] at c
    refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ c
    filter_upwards [rate.eventually hφ] with k hk
    set r := b / |s k|
    have e : V (N + r • g) (s k) (U (φ r).symm (x : J)) = U (φ r).symm (V N (s k) (x : J)) := by
      rw [w.move ⟨(path.moves r).2, (path.moves r).1⟩ hN, Homeomorph.symm_symm, hk]
    have f : V (N + r • g) (s k) (x : J) - x = V (N + r • g) (s k) (x - U (φ r).symm (x : J)) + (U (φ r).symm (x : J) - x) + U (φ r).symm (V N (s k) (x : J) - x) := by
      rw [map_sub, e, map_sub]; abel
    rw [f]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (le_of_eq ?_)) (le_of_eq ((U _).norm_map _)))
    rw [LinearIsometry.norm_map, norm_sub_rev]; rfl
  have im : Tendsto (fun k => |(⟪V (N + (b / |s k|) • g) (s k) (x : J), V N (s k) (x : J)⟫_ℂ).im|) atTop (𝓝 0) := by
    have := (Complex.continuous_im.continuousAt.tendsto.comp (back'.inner back)).abs
    rwa [real x, abs_zero] at this
  filter_upwards [im.eventually_lt_const (show 0 < b ^ 2 by positivity), rate.eventually hR, inf.eventually_ge_atTop 1] with k k1 k2 k3
  have s0 : 0 < |s k| := by linarith
  have r0 : 0 < b / |s k| := div_pos b0 s0
  have a := second w hN hg r0.ne' k2 x hC (s k)
  have e : |(b / |s k|)| * |s k| = b := by rw [abs_of_pos r0, div_mul_cancel₀ _ s0.ne']
  rw [e] at a
  have f : |b / |s k| * ∫ u in (0 : ℝ)..(s k), mean w hN x g u| = b * |average w hN x g (s k)| := by
    unfold average
    rw [abs_mul, abs_mul, abs_of_pos r0, abs_inv]; ring
  have t := (abs_sub_abs_le_abs_sub (b / |s k| * ∫ u in (0 : ℝ)..(s k), mean w hN x g u) (⟪V (N + (b / |s k|) • g) (s k) (x : J), V N (s k) (x : J)⟫_ℂ).im)
  rw [abs_sub_comm, f] at t
  have : b * |average w hN x g (s k)| ≤ b * (b * (1 + C ^ 2)) := by nlinarith
  rw [Real.dist_eq, sub_zero]
  exact (le_of_mul_le_mul_left this b0).trans_lt hb

/-- No energy grows without bound on the state `x`, at any place where the rates vary. -/
def Tame (w : Theory P n V U D H) {N : X → ℝ} (hN : Rates P n N) (x : D) : Prop := ∀ g, Adds P n N g → Bounded w hN x g

/-- **What comes back has no energy on average at any place where the clocks disagree.** This holds for all rates `g` that are zero outside a compact set of places where the rates `N` vary. -/
theorem region (w : Theory P n V U D H) (one : 1 ≤ n) (fin : n ≤ ∞) {N : X → ℝ} (hN : Rates P n N) (x : D) (tame : Tame w hN x) {s : ℕ → ℝ} (inf : Tendsto (fun k => |s k|) atTop atTop) (back : (x : J) ∈ AllOrNone.Along (V N) s)
    {g : X → ℝ} (hg : Smooth P n g) (cpt : IsCompact (tsupport g)) (hv : ∀ p ∈ tsupport g, Varies P N p) : Continuous (mean w hN x g) ∧ Tendsto (fun k => average w hN x g (s k)) atTop (𝓝 0) := by
  have zero : ∀ d, H 0 d = 0 := fun d => by
    have := w.sum hN.1 hN.1 (-1) d
    rw [show N + (-1 : ℝ) • N = 0 by ext p; show N p + -1 * N p = 0; ring] at this
    rw [this]; push_cast; rw [neg_smul, one_smul, add_neg_cancel]
  refine pieces w.atlas fin (Q := fun g => Continuous (mean w hN x g) ∧ Tendsto (fun k => average w hN x g (s k)) atTop (𝓝 0)) ?_ (fun f g hf hg ⟨c, a⟩ ⟨c', a'⟩ => ?_) hg cpt fun p hp => ?_
  · have : mean w hN x 0 = fun _ => 0 := funext fun t => by unfold mean; rw [zero, inner_zero_right]; rfl
    refine ⟨by rw [this]; exact continuous_const, tendsto_const_nhds.congr fun k => ?_⟩
    unfold average; rw [this, intervalIntegral.integral_zero, mul_zero]
  · have : mean w hN x (f + g) = fun t => mean w hN x f t + mean w hN x g t := funext fun t => by
      unfold mean
      have := w.sum hf hg 1 (later w hN x t)
      rw [one_smul, Complex.ofReal_one, one_smul] at this
      rw [this, inner_add_right, Complex.add_re]
    refine ⟨by rw [this]; exact c.add c', ?_⟩
    have b := a.add a'
    rw [add_zero] at b
    refine b.congr fun k => ?_
    unfold average
    rw [this, intervalIntegral.integral_add (c.intervalIntegrable _ _) (c'.intervalIntegrable _ _), mul_add]
  · obtain ⟨c, hc, hs, slope⟩ := hv p hp
    obtain ⟨W, hW, sl⟩ := slides_at w.atlas one hN.1 hc hs slope
    exact ⟨W, hW, fun g hg gW => ⟨Adds.cont w ⟨hg, sl g hg gW⟩ hN x (tame g ⟨hg, sl g hg gW⟩), vanishes w hN ⟨hg, sl g hg gW⟩ x (tame g ⟨hg, sl g hg gW⟩) inf back⟩⟩

/-- The energy of the state `x` does not gather at the places where the clocks agree: at all times, all of it but `ε` belongs to rates that are zero outside a compact set of places where the clocks disagree. -/
def Unpiled (w : Theory P n V U D H) {N : X → ℝ} (hN : Rates P n N) (x : D) : Prop := ∀ ε > 0, ∃ g, Smooth P n g ∧ IsCompact (tsupport g) ∧ (∀ p ∈ tsupport g, Varies P N p) ∧ ∀ t, |mean w hN x N t - mean w hN x g t| ≤ ε

/-- **Energy that never comes back.** Take any universe whose places act on each other in any way, with energies of any sign, and clocks that run forward at any uneven rates. A state whose energy does not gather at the places where the clocks agree, and does not grow without bound, comes back only if its mean energy is exactly zero. -/
theorem empty (w : Theory P n V U D H) (one : 1 ≤ n) (fin : n ≤ ∞) {N : X → ℝ} (hN : Rates P n N) (x : D) (tame : Tame w hN x) (un : Unpiled w hN x) {s : ℕ → ℝ} (inf : Tendsto (fun k => |s k|) atTop atTop) (back : (x : J) ∈ AllOrNone.Along (V N) s) : ⟪(x : J), H N x⟫_ℂ = 0 := by
  have re : (⟪(x : J), H N x⟫_ℂ).re = 0 := by
    refine abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε ε0 => ?_)
    rw [zero_add]
    obtain ⟨g, hg, cpt, hv, hε⟩ := un ε ε0
    obtain ⟨c, a⟩ := region w one fin hN x tame inf back hg cpt hv
    have m : ∀ t, mean w hN x N t = (⟪(x : J), H N x⟫_ℂ).re := fun t => by
      unfold mean later
      rw [w.same hN, (V N t).inner_map_map]
    refine le_of_tendsto (((tendsto_const_nhds (x := (⟪(x : J), H N x⟫_ℂ).re)).sub a).abs.congr' EventuallyEq.rfl |>.trans (by rw [sub_zero])) ?_
    filter_upwards [inf.eventually_ge_atTop 1] with k hk
    have s0 : s k ≠ 0 := fun e => by rw [e, abs_zero] at hk; linarith
    have e : (⟪(x : J), H N x⟫_ℂ).re - average w hN x g (s k) = (s k)⁻¹ * ∫ t in (0 : ℝ)..(s k), ((⟪(x : J), H N x⟫_ℂ).re - mean w hN x g t) := by
      unfold average
      rw [intervalIntegral.integral_sub intervalIntegrable_const (c.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ s0]
    rw [e, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr s0), ← Real.norm_eq_abs (∫ _ in _.._, _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s k) (C := ε) (f := fun t => (⟪(x : J), H N x⟫_ℂ).re - mean w hN x g t) fun t _ => by rw [← m t]; exact hε t
    rw [sub_zero] at this
    linarith
  refine Complex.ext re ?_
  have := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (x : J) (H N x))
  rw [Complex.conj_im, ← w.symm hN] at this
  show _ = (0 : ℝ)
  linarith

/-- **No sharp energy but zero.** A state that stands still under clocks with uneven rates has the energy zero, if its energy does not gather at the places where the clocks agree. -/
theorem sharp (w : Theory P n V U D H) (one : 1 ≤ n) (fin : n ≤ ∞) {N : X → ℝ} (hN : Rates P n N) {x : D} (x0 : x ≠ 0) {e : ℝ} (hx : H N x = (e : ℂ) • (x : J))
    (un : ∀ ε > 0, ∃ g, Smooth P n g ∧ IsCompact (tsupport g) ∧ (∀ p ∈ tsupport g, Varies P N p) ∧ |(⟪(x : J), H N x⟫_ℂ).re - (⟪(x : J), H g x⟫_ℂ).re| ≤ ε) : e = 0 := by
  by_contra e0
  have turn : ∀ t : ℝ, V N t (x : J) = Complex.exp (-Complex.I * (e * t)) • (x : J) := fun t => by
    have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (e * t)) • V N t (x : J)) 0 t := fun t => by
      have a : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (e * t))) (Complex.exp (Complex.I * (e * t)) * (Complex.I * (e * 1))) t := ((((hasDerivAt_id t).ofReal_comp).const_mul (e : ℂ)).const_mul Complex.I).cexp
      refine (a.smul (w.flow hN x t)).congr_deriv ?_
      have : H N ⟨V N t (x : J), w.stays hN t x⟩ = (e : ℂ) • V N t (x : J) := by rw [w.same hN, hx, map_smul]
      rw [this, smul_smul, smul_smul, ← add_smul]
      convert zero_smul ℂ _ using 2; ring
    have c := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, (w.motion hN).none] at c
    conv_rhs => rw [← c, smul_smul, ← Complex.exp_add, show -Complex.I * (e * t) + Complex.I * (e * t) = 0 by ring, Complex.exp_zero, one_smul]
  have un' : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (e * t))‖ = 1 := fun t => by
    rw [show -Complex.I * (e * t) = ((-(e * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
  have la : ∀ t, later w hN x t = Complex.exp (-Complex.I * (e * t)) • x := fun t => Subtype.ext (turn t)
  have me : ∀ g t, mean w hN x g t = (⟪(x : J), H g x⟫_ℂ).re := fun g t => by
    unfold mean
    rw [la, map_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, un']
    norm_num
  let s : ℕ → ℝ := fun k => k * (2 * Real.pi / e)
  have inf : Tendsto (fun k => |s k|) atTop atTop := by
    have : (fun k => |s k|) = fun k : ℕ => (k : ℝ) * |2 * Real.pi / e| := funext fun k => by rw [abs_mul, Nat.abs_cast]
    rw [this]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr (div_ne_zero (by positivity) e0))
  have back : (x : J) ∈ AllOrNone.Along (V N) s := by
    show Tendsto (fun k => V N (s k) (x : J)) atTop (𝓝 x)
    refine tendsto_const_nhds.congr fun k => ?_
    have ec : (e : ℂ) ≠ 0 := by exact_mod_cast e0
    rw [turn, show -Complex.I * (e * (s k : ℝ)) = ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by show -Complex.I * (e * ((k * (2 * Real.pi / e) : ℝ) : ℂ)) = _; push_cast; field_simp, Complex.exp_int_mul_two_pi_mul_I, one_smul]
  have h := empty w one fin hN x (fun g _ => ⟨‖H g x‖, fun t => by rw [la, map_smul, norm_smul, un', one_mul]⟩) (fun ε ε0 => by
    obtain ⟨g, h1, h2, h3, h4⟩ := un ε ε0
    exact ⟨g, h1, h2, h3, fun t => by rw [me, me]; exact h4⟩) inf back
  rw [hx, inner_smul_right] at h
  exact x0 (Subtype.ext (inner_self_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by exact_mod_cast e0))))

/-- **Time for ever from uneven clocks.** Take any universe whose places act on each other in any way, with energies of any sign, and clocks that run forward at uneven rates. Let there be one state whose mean energy is not zero, does not gather at the places where the clocks agree, and does not grow without bound.
    Then, in every state of the universe that the motion with these rates does not change, almost all questions tell time and law, for ever, and they tell one time. -/
theorem clocks (w : Theory P n V U D H) (one : 1 ≤ n) (fin : n ≤ ∞) {N : X → ℝ} (hN : Rates P n N) {x : D} (tame : Tame w hN x) (un : Unpiled w hN x) (some : ⟪(x : J), H N x⟫_ℂ ≠ 0)
    (dense : Dense (D : Set J)) {ψ : D →ₗ[ℂ] ℂ} (proper : Decided.State ψ) (inv : ∀ t (d : D), ψ ⟨V N t (d : J), w.stays hN t d⟩ = ψ d) {S : Type} [Fintype S] (k : S → ℕ) :
    Chance.Sure {q : ∀ s, Fin (k s + 2) → D | (∀ s, Tells (V N) D.subtypeₗᵢ ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime (V N) D.subtypeₗᵢ (q s) (q s')} := by
  have dr : DenseRange D.subtypeₗᵢ := by
    show Dense (Set.range fun d : D => (d : J))
    rw [show Set.range (fun d : D => (d : J)) = (D : Set J) from Subtype.range_coe]; exact dense
  exact Chance.many (w.world hN inv) dr proper (x := x) (fun s inf back => some (empty w one fin hN x tame un inf back)) k

#print axioms second
#print axioms vanishes
#print axioms region
#print axioms empty
#print axioms sharp
#print axioms clocks
end Evened
