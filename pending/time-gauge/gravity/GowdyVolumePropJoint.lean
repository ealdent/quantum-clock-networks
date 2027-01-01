import GowdyVolumePropBase

/-! # Norm continuity in reciprocal scale and both times -/
noncomputable section
namespace ADM.Gowdy.VolumeProp
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Model E)

def evolution (r a b : ℝ) := (path A r).U 1 a b

theorem evolution_joint_H :
    Continuous (fun z : ℝ × ℝ => (path A z.1).H z.2) :=
  (A.P_cont.comp continuous_snd).add (continuous_fst.smul (A.C_cont.comp continuous_snd))

theorem uniform (r a b : ℝ) :
    TendstoUniformlyOn (fun w : ℝ => fun t : ℝ × ℝ => evolution A w t.1 t.2)
      (fun t : ℝ × ℝ => evolution A r t.1 t.2) (𝓝 r) (Icc a b ×ˢ Icc a b) := by
  have hs : TendstoUniformlyOn (fun w : ℝ => (path A w).H)
      (path A r).H (𝓝 r) (Icc a b) := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have hc : Continuous (fun q : ℝ × Icc a b => (path A q.1).H q.2.val) :=
      (evolution_joint_H A).comp (continuous_fst.prodMk continuous_snd.subtype_val)
    exact Continuous.tendstoUniformly (fun w : ℝ => fun t : Icc a b => (path A w).H t) hc r
  exact (path A r).tendstoUniformlyOn 1 (a := a) (b := b) (l := 𝓝 r) (path A) hs

theorem evolution_joint :
    Continuous (fun q : ℝ × ℝ × ℝ => evolution A q.1 q.2.1 q.2.2) := by
  refine continuous_iff_continuousAt.mpr ?_
  intro q
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let a := min q.2.1 q.2.2 - 1
  let b := max q.2.1 q.2.2 + 1
  have h₁ : q.2.1 ∈ Ioo a b :=
    ⟨(sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _),
      (le_max_left _ _).trans_lt (lt_add_one _)⟩
  have h₂ : q.2.2 ∈ Ioo a b :=
    ⟨(sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _),
      (le_max_right _ _).trans_lt (lt_add_one _)⟩
  have hz := (continuous_fst.tendsto q).eventually
    (Metric.tendstoUniformlyOn_iff.mp (uniform A q.1 a b) _ (half_pos hε))
  have ht : ∀ᶠ w in 𝓝 q, w.2 ∈ Icc a b ×ˢ Icc a b := by
    apply (continuous_snd.tendsto q).eventually
    have h : Ioo a b ×ˢ Ioo a b ∈ 𝓝 q.2 :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨h₁,h₂⟩
    filter_upwards [h] with w hw
    exact ⟨Ioo_subset_Icc_self hw.1,Ioo_subset_Icc_self hw.2⟩
  have hc := Metric.tendsto_nhds.mp
    (((path A q.1).U_joint 1).comp continuous_snd |>.tendsto q) _ (half_pos hε)
  filter_upwards [hz,ht,hc] with w hw hwt hwc
  exact lt_of_le_of_lt (dist_triangle _ (evolution A q.1 w.2.1 w.2.2) _)
    ((add_lt_add ((dist_comm _ _).trans_lt (hw w.2 hwt)) hwc).trans_eq (add_halves ε))

theorem joint :
    ContinuousOn (fun z : ℝ × ℝ × ℝ × E =>
      U A z.1 z.2.1 z.2.2.1 z.2.2.2) {z | z.1 ≠ 0} := by
  have hc : ContinuousOn (fun z : ℝ × ℝ × ℝ × E => (z.1⁻¹,z.2.1,z.2.2.1)) {z | z.1 ≠ 0} :=
    (continuous_fst.continuousOn.inv₀ (fun _ h => h)).prodMk
      ((continuous_snd.fst.prodMk continuous_snd.snd.fst).continuousOn)
  exact ((evolution_joint A).comp_continuousOn hc).clm_apply continuous_snd.snd.snd.continuousOn

theorem joint_times (k : ℝ) (x : E) :
    Continuous (fun t : ℝ × ℝ => U A k t.1 t.2 x) :=
  ((path A k⁻¹).U_joint 1).clm_apply continuous_const

theorem fibre_joint (a b : ℝ) :
    Continuous (fun z : ℝ × E => (path A z.1).evolve 1 a b z.2) := by
  have h : Continuous (fun z : ℝ × E => (z.1,a,b)) :=
    continuous_fst.prodMk (continuous_const (y := (a,b)))
  have hc : Continuous (fun z : ℝ × E => evolution A z.1 a b z.2) :=
    ((evolution_joint A).comp h).clm_apply continuous_snd
  exact hc

omit [CompleteSpace E] [InnerProductSpace ℂ E] in
private theorem inv_strong (V : ℝ → E → E) (hV : Continuous (fun z : ℝ × E => V z.1 z.2))
    {x : ℝ → E} (hx : StronglyMeasurable x) :
    StronglyMeasurable (fun k : ℝ => V k⁻¹ (x k)) := by
  have hm : StronglyMeasurable (fun k : ℝ => k⁻¹) :=
    (show Measurable (fun k : ℝ => k⁻¹) from measurable_inv).stronglyMeasurable
  have hf : StronglyMeasurable (fun k : ℝ => (k⁻¹,x k)) := hm.prodMk hx
  exact hV.comp_stronglyMeasurable hf

theorem fibre_strong (a b : ℝ) {x : ℝ → E} (hx : StronglyMeasurable x) :
    StronglyMeasurable (fun k : ℝ => U A k a b (x k)) := by
  unfold U
  exact inv_strong (fun r y => (path A r).evolve 1 a b y) (fibre_joint A a b) hx

#print axioms evolution
#print axioms evolution_joint_H
#print axioms uniform
#print axioms evolution_joint
#print axioms joint
#print axioms joint_times
#print axioms fibre_joint
#print axioms fibre_strong

end ADM.Gowdy.VolumeProp
