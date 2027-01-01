import EinsteinLoopSign

/-! # Escape of the imaginary part along every cofinal set of sites -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable (e : Catalog) {s t c : ℝ} {f : ℝ → ℂ}

theorem cofinite_sum : Tendsto (fun g : Ordered e => (frequencies g.val).sum) cofinite atTop := by
  refine tendsto_atTop.mpr (fun R => ?_)
  have hp : 0 < max 1 R := lt_max_of_lt_left one_pos
  filter_upwards [(Burst.eighth_sum e).tendsto_cofinite_zero.eventually
    (gt_mem_nhds (show 0 < 1/(max 1 R)^8 by positivity))] with g hg
  change 1 / (frequencies g.val).sum^8 < 1/(max 1 R)^8 at hg
  by_contra! h
  exact (not_le.mpr hg) (one_div_le_one_div_of_le (pow_pos (frequencies g.val).positive _)
    (pow_le_pow_left₀ (frequencies g.val).positive.le
      (h.le.trans (le_max_right _ _)) _))

theorem high_cone (h : Bump s t f) (hc : c ≠ 0) (ha : Active s t f) :
    ∃ A R : ℝ, 0 < A ∧ 1 ≤ R ∧
      (∀ g : Triad, R ≤ (frequencies g).sum → 0 ≤ -(term e s t c f g).im) ∧
      ∀ g : Triad, R ≤ (frequencies g).sum →
        (1/200:ℝ) * (frequencies g).sum^2 ≤ |V g| → A ≤ -(term e s t c f g).im := by
  obtain ⟨L,R,hL,hR,hb⟩ := sign_tail e h hc ha
  have hH := Complex.ofReal_ne_zero.mp (rate_ne hc)
  refine ⟨hubble c^6/10000*L,R,by positivity,hR,fun g hg => ?_,fun g hg hV => ?_⟩
  · exact nonneg_of_mul_nonneg_left ((mul_nonneg (density_nonneg _ _) hL.le).trans (hb g hg))
      (frequencies g).positive
  · apply (mul_le_mul_iff_left₀ (frequencies g).positive).mp
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (cone_density c g hV) hL.le).trans (hb g hg)

theorem negative_tail (h : Bump s t f) (hc : c ≠ 0) (ha : Active s t f) :
    (∀ᶠ g : Ordered e in cofinite, 0 ≤ -(term e s t c f g.val).im) ∧
    ¬ Summable (fun g : Ordered e => -(term e s t c f g.val).im) := by
  obtain ⟨A,R,hA,hR,hn,hb⟩ := high_cone e h hc ha
  refine ⟨((cofinite_sum e).eventually (eventually_ge_atTop R)).mono fun g hg => hn _ hg,
    Shell.weight_test e _ (R := R) hA ?_⟩
  intro g _ _ _ hV hg
  rw [term_orient]
  exact (div_le_self hA.le (one_le_pow₀ (hR.trans hg))).trans (hb g hg hV)

theorem divergent_sums {ι : Type} {F : ι → ℝ} (hn : ∀ᶠ g in cofinite, 0 ≤ F g)
    (h : ¬ Summable F) : Tendsto (fun A : Finset ι => ∑ g ∈ A, F g) atTop atTop := by
  classical
  have hf := eventually_cofinite.mp hn
  let p := fun g => max 0 (-F g)
  have hp : Summable p := by
    apply summable_of_ne_finset_zero (s := hf.toFinset)
    intro g hg
    simp only [Set.Finite.mem_toFinset,mem_setOf_eq,not_not] at hg
    exact max_eq_left (neg_nonpos.mpr hg)
  have hb : ¬Summable (fun g => F g + p g) := by
    intro hu
    exact h (by simpa using hu.sub hp)
  have he (g : ι) : 0 ≤ F g + p g := by unfold p; linarith [le_max_right (0:ℝ) (-F g)]
  apply tendsto_atTop.mpr
  intro M
  have h₁ : ∃ A : Finset ι, M + ∑' g, p g < ∑ g ∈ A, (F g + p g) := by
    by_contra! h₁
    exact hb (summable_of_sum_le he h₁)
  obtain ⟨A,hA⟩ := h₁
  filter_upwards [eventually_ge_atTop A] with B hB
  have he' := hA.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hB (fun g _ _ => he g))
  rw [Finset.sum_add_distrib] at he'
  have hz : ∑ g ∈ B, p g ≤ ∑' g, p g := hp.sum_le_tsum B (fun _ _ => le_max_left _ _)
  linarith only [he',hz]

theorem divergence (h : Bump s t f) (hc : c ≠ 0) (ha : Active s t f) :
    Tendsto (fun K => (total e s t c f K).im) atTop atBot := by
  have hn := negative_tail e h hc ha
  have hu := (divergent_sums hn.1 hn.2).comp (cutoff_tendsto e)
  simp only [Function.comp_def,Finset.sum_neg_distrib] at hu
  simpa only [total,Complex.im_sum,Function.comp_def,neg_neg] using tendsto_neg_atTop_atBot.comp hu

#print axioms high_cone
#print axioms negative_tail
#print axioms divergence
end ADM.Quantum.HJ.TensorCubic.Loop
