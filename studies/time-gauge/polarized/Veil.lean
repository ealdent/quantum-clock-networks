import Grasp
import Grain
import Rim
import Torn

/- **Events behind a haze.** Take any weight in time and blur it with a haze. If the haze is wider than half a unit, the average of the geometry is an operator, whatever the weight. If it is narrower and the weight has sharp ends, there is no such operator. -/
namespace Veil
open Swaps Mirror Weave Entries Relations Conjugate Shift Halfplane Glide Evolve Faithful Metric Pulse Blur Lone Cuts Haze Grain Grasp Averages Torn
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Real

variable {g : ℝ → ℝ} {ε : ℝ}

/-- The weight `g`, blurred by a haze of the width `ε`. -/
noncomputable def veil (g : ℝ → ℝ) (ε t : ℝ) : ℝ := ∫ c, g c * haze ε c t

/-- The haze for complex instants. -/
noncomputable def hazeC (ε c : ℝ) (ζ : ℂ) : ℂ := (ε / π : ℝ) * ((ζ - c) ^ 2 + ε ^ 2)⁻¹

theorem hazeC_real (ε c t : ℝ) : hazeC ε c t = haze ε c t := by
  rw [hazeC, haze]
  push_cast
  rfl

/-- Below the height of the haze its denominator stays away from zero. -/
theorem denominator {d : ℝ} (d0 : 0 < d) (c : ℝ) {ζ : ℂ} (h : |ζ.im| ≤ ε - d) : (ζ.re - c) ^ 2 + d ^ 2 ≤ ‖(ζ - c) ^ 2 + (ε : ℂ) ^ 2‖ := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have f : (ζ - c) ^ 2 + (ε : ℂ) ^ 2 = (ζ - (c + ε * Complex.I)) * (ζ - (c + (-ε : ℝ) * Complex.I)) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [f, norm_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, square_sum, square_sum, sq]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity) <;> nlinarith

theorem hazeC_bound {d : ℝ} (d0 : 0 < d) (e0 : 0 < ε) (c : ℝ) {ζ : ℂ} (h : |ζ.im| ≤ ε - d) : ‖hazeC ε c ζ‖ ≤ ε / π * ((ζ.re - c) ^ 2 + d ^ 2)⁻¹ := by
  rw [hazeC, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (denominator d0 c h)) (by positivity)

theorem hazeC_smooth (c : ℝ) {ζ : ℂ} (h : |ζ.im| < ε) : DifferentiableAt ℂ (hazeC ε c) ζ := by
  have n : (ζ - c) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := fun e => by
    have := denominator (ε := ε) (d := ε - |ζ.im|) (by linarith) c (ζ := ζ) (by linarith)
    rw [e, norm_zero] at this
    nlinarith [sq_nonneg (ζ.re - c), pow_pos (show 0 < ε - |ζ.im| by linarith) 2]
  unfold hazeC
  exact (differentiableAt_const _).mul (DifferentiableAt.inv (by fun_prop) n)

theorem hazeC_measurable (ε : ℝ) (ζ : ℂ) : Measurable fun c : ℝ => hazeC ε c ζ := by unfold hazeC; fun_prop

/-- **A veiled weight is soft** up to every height below the width of the haze. -/
theorem veil_soft (gi : Integrable g) {σ : ℝ} (s0 : 0 ≤ σ) (se : σ < ε) : Soft σ (veil g ε) := by
  have e0 : 0 < ε := by linarith
  have d0 : 0 < ε - σ := by linarith
  let D : ℝ → ℝ := fun x => ∫ c, |g c| * (ε / π * ((x - c) ^ 2 + (ε - σ) ^ 2)⁻¹)
  have Fm : Measurable fun p : ℝ × ℝ => ε / π * ((p.1 - p.2) ^ 2 + (ε - σ) ^ 2)⁻¹ := by fun_prop
  have Fi : Integrable (fun p : ℝ × ℝ => |g p.2| * (ε / π * ((p.1 - p.2) ^ 2 + (ε - σ) ^ 2)⁻¹)) (volume.prod volume) := by
    refine (integrable_prod_iff' ((gi.abs.aestronglyMeasurable.comp_snd).mul Fm.aestronglyMeasurable)).mpr ⟨Eventually.of_forall fun c => ?_, ?_⟩
    · show Integrable fun x => |g c| * (ε / π * ((x - c) ^ 2 + (ε - σ) ^ 2)⁻¹)
      exact ((bump_integrable d0 c).const_mul _).const_mul _
    · have e : ∀ c, ∫ x, ‖|g c| * (ε / π * ((x - c) ^ 2 + (ε - σ) ^ 2)⁻¹)‖ = |g c| * (ε / π * (π / (ε - σ))) := fun c => by
        rw [← bump_total d0 c, ← integral_const_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (by positivity))
      show Integrable fun c => ∫ x, ‖|g c| * (ε / π * ((x - c) ^ 2 + (ε - σ) ^ 2)⁻¹)‖
      simp only [e]
      exact gi.abs.mul_const _
  have small : ∀ (x c : ℝ), ε / π * ((x - c) ^ 2 + (ε - σ) ^ 2)⁻¹ ≤ ε / π * ((ε - σ) ^ 2)⁻¹ := fun x c =>
    mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (x - c)])) (by positivity)
  refine ⟨fun ζ => ∫ c, (g c : ℂ) * hazeC ε c ζ, fun ζ hζ => ?_, fun t => ?_, D, Fi.integral_prod_left, fun s hs => ?_, fun x y y0 ys => ?_⟩
  · refine DifferentiableAt.differentiableWithinAt ?_
    refine Ends.holo (r := (ε - σ) / 2) (by linarith) (bound := fun c => |g c| * (ε / π * (((ε - σ) / 2) ^ 2)⁻¹)) (gi.abs.mul_const _) (fun z _ => gi.ofReal.aestronglyMeasurable.mul (hazeC_measurable ε z).aestronglyMeasurable) (Eventually.of_forall fun c z hz => ?_) (Eventually.of_forall fun c z hz => ?_)
    · have h1 := (Complex.abs_im_le_norm (z - ζ)).trans_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hz)
      rw [Complex.sub_im, abs_lt] at h1
      refine ((differentiableAt_const _).mul (hazeC_smooth c ?_)).differentiableWithinAt
      rw [abs_lt]
      constructor <;> linarith [hζ.1, hζ.2]
    · have h1 := (Complex.abs_im_le_norm (z - ζ)).trans_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hz)
      rw [Complex.sub_im, abs_lt] at h1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((hazeC_bound (d := (ε - σ) / 2) (by linarith) e0 c ?_).trans ?_) (abs_nonneg _)
      · rw [abs_le]
        constructor <;> linarith [hζ.1, hζ.2]
      · exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (z.re - c)])) (by positivity)
  · show ∫ c, (g c : ℂ) * hazeC ε c t = ((∫ c, g c * haze ε c t : ℝ) : ℂ)
    refine Eq.trans ?_ integral_ofReal
    exact integral_congr_ae (Eventually.of_forall fun c => by simp only [hazeC_real]; push_cast; rfl)
  · have z : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
    rw [z]
    refine tendsto_integral_of_dominated_convergence (fun c => |g c| * (ε / π * ((ε - σ) ^ 2)⁻¹)) (fun n => gi.abs.aestronglyMeasurable.mul (show AEStronglyMeasurable (fun c : ℝ => ε / π * ((s n - c) ^ 2 + (ε - σ) ^ 2)⁻¹) volume from (by fun_prop : Measurable _).aestronglyMeasurable)) (gi.abs.mul_const _) (fun n => Eventually.of_forall fun c => ?_) (Eventually.of_forall fun c => ?_)
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (small _ _) (abs_nonneg _)
    · simpa using (bump_far (ε - σ) c (ε / π) s hs).const_mul |g c|
  · refine norm_integral_le_of_norm_le (gi.abs.bdd_mul' (c := ε / π * ((ε - σ) ^ 2)⁻¹) (by fun_prop : Measurable fun c : ℝ => ε / π * ((x - c) ^ 2 + (ε - σ) ^ 2)⁻¹).aestronglyMeasurable (Eventually.of_forall fun c => ?_) |>.congr (Eventually.of_forall fun c => mul_comm _ _)) (Eventually.of_forall fun c => ?_)
    · rw [Real.norm_of_nonneg (by positivity)]
      exact small x c
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have im : ((x : ℂ) + y * Complex.I).im = y := by simp
      have re : ((x : ℂ) + y * Complex.I).re = x := by simp
      have := hazeC_bound (ε := ε) d0 e0 c (ζ := x + y * Complex.I) (by rw [im, abs_of_nonneg y0]; linarith)
      rw [re] at this
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)

/-- **Blurring twice**: the average over the veiled weight is the average over the weight of what is seen through the haze. -/
theorem veil_swap (gi : Integrable g) (e0 : 0 < ε) {m : ℝ → ℂ} (mc : Continuous m) {C : ℝ} (hC : ∀ w, ‖m w‖ ≤ C) :
    ∫ w, (veil g ε w : ℂ) * m w = ∫ c, (g c : ℂ) * ∫ w, (haze ε c w : ℂ) * m w := by
  have hm : Measurable fun p : ℝ × ℝ => haze ε p.1 p.2 := by unfold haze; fun_prop
  have dom : Integrable (fun p : ℝ × ℝ => |g p.1| * haze ε p.1 p.2 * C) (volume.prod volume) := by
    refine Integrable.mul_const ((integrable_prod_iff (gi.abs.aestronglyMeasurable.comp_fst.mul hm.aestronglyMeasurable)).mpr ⟨Eventually.of_forall fun c => ?_, ?_⟩) C
    · show Integrable fun w => |g c| * haze ε c w
      exact (haze_integrable e0 c).const_mul _
    · have e : ∀ c, ∫ w, ‖|g c| * haze ε c w‖ = |g c| := fun c => by
        calc ∫ w, ‖|g c| * haze ε c w‖ = ∫ w, |g c| * haze ε c w := integral_congr_ae (Eventually.of_forall fun w => Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (haze_pos e0 c w).le))
          _ = |g c| := by rw [integral_const_mul, haze_total e0, mul_one]
      show Integrable fun c => ∫ w, ‖|g c| * haze ε c w‖
      simp only [e]
      exact gi.abs
  have Fi : Integrable (fun p : ℝ × ℝ => (g p.1 : ℂ) * ((haze ε p.1 p.2 : ℂ) * m p.2)) (volume.prod volume) := by
    refine dom.mono' (gi.ofReal.aestronglyMeasurable.comp_fst.mul ((Complex.measurable_ofReal.comp hm).aestronglyMeasurable.mul (mc.comp continuous_snd).aestronglyMeasurable)) (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (haze_pos e0 _ _).le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC _) (haze_pos e0 _ _).le) (abs_nonneg _)
  have e : ∀ w, (veil g ε w : ℂ) * m w = ∫ c, (g c : ℂ) * ((haze ε c w : ℂ) * m w) := fun w => by
    rw [veil, show ((∫ c, g c * haze ε c w : ℝ) : ℂ) = ∫ c, ((g c * haze ε c w : ℝ) : ℂ) from integral_ofReal.symm, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun c => by simp only []; push_cast; ring)
  simp only [e]
  rw [← integral_integral_swap (f := fun c w => (g c : ℂ) * ((haze ε c w : ℂ) * m w)) Fi]
  exact integral_congr_ae (Eventually.of_forall fun c => integral_const_mul _ _)

theorem metric_tame (a b : Bool) (v u : Deep (1 / 2)) : Continuous (fun w => metric w a b v u) ∧ ∃ C, ∀ w, ‖metric w a b v u‖ ≤ C := by
  have one : ∀ c, Continuous (fun w => ⟪feel a c w v, feel b c w u⟫_ℂ) ∧ ∃ C, ∀ w, ‖⟪feel a c w v, feel b c w u⟫_ℂ‖ ≤ C := fun c => by
    obtain ⟨c1, B, hB⟩ := feel_tame a c v
    obtain ⟨c2, C, hC⟩ := feel_tame b c u
    exact ⟨c1.inner c2, B * C, fun w => (norm_inner_le_norm _ _).trans (mul_le_mul (hB w) (hC w) (norm_nonneg _) ((norm_nonneg _).trans (hB w)))⟩
  choose h C hC using one
  simp only [metric]
  exact ⟨continuous_finset_sum _ fun c _ => h c, ∑ c, C c, fun w => (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => hC c w)⟩

/-- The average over a veiled weight, between a state and empty space. -/
theorem veil_empty (gi : Integrable g) (e : 1 / 2 < ε) (a b : Bool) (v : Deep (1 / 2)) : blend (veil g ε) a b v void = ∫ c, (g c : ℂ) * ⟪into v.1, lone a b (ε - c * Complex.I)⟫_ℂ := by
  obtain ⟨mc, C, hC⟩ := metric_tame a b v void
  rw [blend, veil_swap gi (by linarith) mc hC]
  exact integral_congr_ae (Eventually.of_forall fun c => by simp only [one_wave a b e c v])

/-- **A haze of less than half a unit is too thin to hide sharp ends.** Let the weight `g` vanish on some stretch of time, and blur it with a haze of the width `ε < 1/2`. If the average, applied to empty space, is a state, then `g` is zero. -/
theorem too_thin (gi : Integrable g) {p q : ℝ} (pq : p < q) (gz : ∀ t ∈ Ioo p q, g t = 0) (e0 : 0 < ε) (e : ε < 1 / 2) (a b : Bool) (R : ℝ) (x : Space)
    (h : ∀ u : Deep (1 / 2), u.1 ∈ Deep R → ⟪into u.1, x⟫_ℂ = blend (veil g ε) a b u void) : g =ᵐ[volume] 0 := by
  let G : ℝ → ℂ := fun t => (g t : ℂ)
  have Gi : Integrable G := gi.ofReal
  have Gz : ∀ t ∈ Ioo p q, G t = 0 := fun t ht => by simp only [G, gz t ht, Complex.ofReal_zero]
  have d0 : 0 < 1 / 2 - ε := by linarith
  let κ : ℂ → ℂ := fun s => if a = b then s / (s - 1) else s / (s ^ 2 - 1)
  have big : ∀ z : ℂ, |R| + 1 < z.re → ⟪x, lone a b z⟫_ℂ = ∫ c, G c * κ (z + ε + c * Complex.I) := fun z hz => by
    have h1 : 1 / 2 < z.re := by linarith [abs_nonneg R]
    have m := lone_deep a b (1 / 2) z (by rw [half]; linarith [abs_nonneg R])
    obtain ⟨mc, C, hC⟩ := metric_tame a b ⟨_, m⟩ void
    have t := h ⟨_, m⟩ (lone_deep a b R z (by linarith))
    rw [blend, veil_swap gi e0 mc hC] at t
    rw [lone_eq a b h1, ← inner_conj_symm, t, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    show conj ((g c : ℂ) * ∫ w, (haze ε c w : ℂ) * metric w a b ⟨_, m⟩ void) = (g c : ℂ) * κ (z + ε + c * Complex.I)
    rw [seen_lone a b e0 c h1 (by linarith [abs_nonneg R]) m, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  -- the overlap as a function of the point, which goes on across the line
  let H : ℂ → ℂ := fun z => if a = b then ⟪x, lone a b (z + (1 - ε : ℝ))⟫_ℂ - ∫ t, G t else 2 * ⟪x, lone a b (z + (1 - ε : ℝ))⟫_ℂ - Ends.trace G (z + 2)
  have shiftd : DifferentiableOn ℂ (fun z => ⟪x, lone a b (z + (1 - ε : ℝ))⟫_ℂ) {z | -(1 / 2 - ε) < z.re} :=
    ((lone_fair a b).smooth x).comp (f := fun z : ℂ => z + (1 - ε : ℝ)) (differentiableOn_id.add_const _) fun z hz => by
      have : -(1 / 2 - ε) < z.re := hz
      show 1 / 2 < (z + (1 - ε : ℝ)).re
      rw [Complex.add_re, Complex.ofReal_re]
      linarith
  have Hd : DifferentiableOn ℂ H {z | -(1 / 2 - ε) < z.re} := by
    simp only [H]
    split_ifs
    · exact shiftd.sub_const _
    · refine (shiftd.const_mul 2).sub fun z hz => ?_
      have hz' : -(1 / 2 - ε) < z.re := hz
      have n : (z + 2).re ≠ 0 := by rw [Complex.add_re]; norm_num; linarith
      exact ((Ends.trace_smooth Gi Gz (Or.inl n)).comp z (differentiableAt_id.add_const 2)).differentiableWithinAt
  have eq : ∀ z : ℂ, |R| + 1 < z.re → H z = Ends.trace G z := fun z hz => by
    have z0 : 0 < z.re := by linarith [abs_nonneg R]
    have z2 : 0 < (z + 2).re := by rw [Complex.add_re]; norm_num; linarith
    have b1 := big (z + (1 - ε : ℝ)) (by rw [Complex.add_re, Complex.ofReal_re]; linarith)
    have s : ∀ c : ℝ, z + (1 - ε : ℝ) + ε + c * Complex.I = z + c * Complex.I + 1 := fun c => by push_cast; ring
    have n0 : ∀ c : ℝ, z + c * Complex.I ≠ 0 := fun c e => by have := congrArg Complex.re e; simp at this; linarith
    have n2 : ∀ c : ℝ, z + c * Complex.I + 2 ≠ 0 := fun c e => by have := congrArg Complex.re e; simp at this; linarith
    simp only [s] at b1
    simp only [H]
    split_ifs with ab
    · have k : ∀ c : ℝ, G c * κ (z + c * Complex.I + 1) = G c + G c * (z + c * Complex.I)⁻¹ := fun c => by
        simp only [κ, if_pos ab]
        rw [add_sub_cancel_right]
        field_simp [n0 c]
      simp only [k] at b1
      rw [b1, integral_add Gi (kernel_integrable Gi z0), add_sub_cancel_left]
      rfl
    · have k : ∀ c : ℝ, 2 * (G c * κ (z + c * Complex.I + 1)) = G c * (z + c * Complex.I)⁻¹ + G c * (z + 2 + c * Complex.I)⁻¹ := fun c => by
        simp only [κ, if_neg ab]
        have := n0 c
        have := n2 c
        rw [show (z + c * Complex.I + 1) ^ 2 - 1 = (z + c * Complex.I) * (z + c * Complex.I + 2) by ring, show z + 2 + c * Complex.I = z + c * Complex.I + 2 by ring]
        field_simp
        ring
      rw [b1, ← integral_const_mul]
      simp only [k]
      rw [integral_add (kernel_integrable Gi z0) (kernel_integrable Gi z2)]
      exact add_sub_cancel_right _ _
  have zero : G =ᵐ[volume] 0 := Ends.nowhere Gi fun z hz => Ends.across Gi pq Gz d0 Hd (fun z z0 => Ends.unique (c := 0) (d := |R| + 1) (Hd.mono fun w hw => by
    have : 0 < w.re := hw
    show -(1 / 2 - ε) < w.re
    linarith) (fun w hw => (Ends.trace_smooth Gi Gz (Or.inl (ne_of_gt hw))).differentiableWithinAt) eq z0) hz
  refine zero.mono fun t ht => ?_
  have : ((g t : ℝ) : ℂ) = 0 := ht
  exact_mod_cast this

#print axioms hazeC_real
#print axioms denominator
#print axioms hazeC_bound
#print axioms hazeC_smooth
#print axioms hazeC_measurable
#print axioms veil_soft
#print axioms veil_swap
#print axioms metric_tame
#print axioms veil_empty
#print axioms too_thin
end Veil
