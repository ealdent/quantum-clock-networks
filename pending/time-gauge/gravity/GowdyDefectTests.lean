import GowdyDefectCharge

/-! # Convergence with moving time and space tests -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


open MeasureTheory
open scoped Interval

variable {a b s t : ℝ} {w g : Field} {f : ℕ → Field}

theorem compact_integral {ι : Type} {p : Filter ι} {F : ι → ℝ → ℝ} {G : ℝ → ℝ}
    {U : Set ℝ} (ho : IsOpen U) (hsub : uIcc a b ⊆ U)
    (hF : ∀ᶠ i in p, IntervalIntegrable (F i) volume a b)
    (hG : ContinuousOn G U)
    (h : ∀ x ∈ U, Tendsto (fun y : ι × ℝ => F y.1 y.2) (p ×ˢ 𝓝 x) (𝓝 (G x))) :
    Tendsto (fun i => ∫ x in a..b, F i x) p (𝓝 (∫ x in a..b, G x)) := by
  have hl : TendstoLocallyUniformlyOn F G p U :=
    ho.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun x hx =>
      (((hG.continuousAt (ho.mem_nhds hx)).tendsto.comp tendsto_snd).prodMk_nhds
        (h x hx)).mono_right (nhds_le_uniformity _)
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hl _ hsub isCompact_uIcc
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε / (|b-a|+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hF,Metric.tendstoUniformlyOn_iff.mp hu δ hd] with i hi hb
  rw [dist_eq_norm,← intervalIntegral.integral_sub hi (hG.mono hsub).intervalIntegrable]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C:=δ) ?_) ?_
  · intro x hx
    rw [← dist_eq_norm,dist_comm]
    exact (hb x (uIoc_subset_uIcc hx)).le
  exact (mul_lt_mul_of_pos_left (lt_add_one |b-a|) hd).trans_eq
    (div_mul_cancel₀ _ (by positivity))

def integrated (a b : ℝ) (g : Field) (t : ℝ) := ∫ x in a..b, g (t,x)
def test (a b : ℝ) (w g : Field) := integrated a b (w*g)

theorem spatial (h : ContinuousOn g halfPlane) (ht : 0 < t) :
    Continuous (fun x => g (t,x)) :=
  h.comp_continuous (f:=fun x => (t,x)) (by fun_prop) fun _ => ht

theorem at_half (h : ContinuousOn g halfPlane) (z : Point) (hz : 0 < z.1) :
    ContinuousAt g z := h.continuousAt (halfPlane_open.mem_nhds hz)

theorem integrated_cont (hg : ContinuousOn g halfPlane) (a b : ℝ) :
    ContinuousOn (integrated a b g) (Ioi 0) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  refine compact_integral (F:=fun r x => g (r,x)) (G:=fun x => g (t,x))
    isOpen_univ (subset_univ _) ?_ (spatial hg ht).continuousOn ?_
  · filter_upwards [Ioi_mem_nhds ht] with r hr
    exact (spatial hg hr).intervalIntegrable _ _
  intro x _
  exact (at_half hg (t,x) ht).tendsto.mono_left (by rw [nhds_prod_eq])

def clock (t : ℝ) := (atTop : Filter ℕ) ×ˢ 𝓝 t

theorem clock_pos (ht : 0 < t) : ∀ᶠ y in clock t, 0 < y.2 :=
  tendsto_snd.eventually (Ioi_mem_nhds ht)

theorem sampled (h : ∀ z : Point, 0 < z.1 →
    Tendsto (fun y : Sample => f y.1 y.2) (near z) (𝓝 (g z))) (ht : 0 < t) (x : ℝ) :
    Tendsto (fun y : ℕ × ℝ => f y.1 (y.2,x)) (clock t) (𝓝 (g (t,x))) := by
  exact (h (t,x) ht).comp (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds))

theorem integrated_joint (hf : ∀ n, ContinuousOn (f n) halfPlane)
    (hg : ContinuousOn g halfPlane)
    (h : ∀ z : Point, 0 < z.1 → Tendsto (fun y : Sample => f y.1 y.2) (near z) (𝓝 (g z)))
    (a b : ℝ) (ht : 0 < t) :
    Tendsto (fun y : ℕ × ℝ => integrated a b (f y.1) y.2) (clock t) (𝓝 (integrated a b g t)) := by
  refine compact_integral (F:=fun (y : ℕ × ℝ) x => f y.1 (y.2,x)) (G:=fun x => g (t,x))
    isOpen_univ (subset_univ _) ?_ (spatial hg ht).continuousOn ?_
  · filter_upwards [clock_pos ht] with y hy
    exact (spatial (hf y.1) hy).intervalIntegrable _ _
  intro x _
  exact (h (t,x) ht).comp
    ((tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).prodMk_nhds
      tendsto_snd))

theorem test_joint (hf : ∀ n, ContinuousOn (f n) halfPlane)
    (hg : ContinuousOn g halfPlane)
    (h : ∀ z : Point, 0 < z.1 → Tendsto (fun y : Sample => f y.1 y.2) (near z) (𝓝 (g z)))
    (hw : ContinuousOn w halfPlane) (a b : ℝ) (ht : 0 < t) :
    Tendsto (fun y : ℕ × ℝ => test a b w (f y.1) y.2) (clock t) (𝓝 (test a b w g t)) := by
  exact integrated_joint (f:=fun n => w * f n) (g:=w*g) (fun n => hw.mul (hf n)) (hw.mul hg)
    (fun z hz => ((at_half hw z hz).tendsto.comp (at_point z)).mul (h z hz)) a b ht

#print axioms compact_integral
#print axioms integrated_cont
#print axioms test_joint

end ADM.Gowdy.Defect
