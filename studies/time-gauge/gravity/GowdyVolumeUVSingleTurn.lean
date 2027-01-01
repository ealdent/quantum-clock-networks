import GowdyVolumeUVSingleBase

/-! # An upward crossing between two downward returns -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)
open VolumeUVZeno (compressed factor Step Locality project_inner)
open VolumeUVCdf (cdf_shift cdf_top cdf_bot)
open Product (site)
open ArealFree (lift)

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ} {A K : ℝ} {f : Weyl.H}
open Set
variable {B C c l u d : ℝ}

def Turns (p : ℝ → ℝ) (B A C : ℝ) : Prop :=
  p A < p B ∧ p C < p A ∧
  ∃ t s : ℝ, B < t ∧ t < A ∧ A < s ∧ s < C ∧ p t < p A ∧ p A < p s

def Triple (p : ℝ → ℝ) (B A C : ℝ) : Prop :=
  ∃ t s : ℝ, B < t ∧ t < A ∧ A < s ∧ s < C ∧ p t = p A ∧ p s = p A

theorem turns_of_rate {p : ℝ → ℝ} (hl : B < A) (hr : A < C)
    (hb : p A < p B) (hc : p C < p A)
    (ht : Tendsto (fun h => (p (A+h) - p A) / h) (𝓝[≠] 0) atTop) : Turns p B A C := by
  have he := ht.eventually (eventually_gt_atTop 0)
  have hm : ∀ᶠ h : ℝ in 𝓝[<] 0, 0 < (p (A+h) - p A) / h :=
    he.filter_mono (nhdsLT_le_nhdsNE _)
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < (p (A+h) - p A) / h :=
    he.filter_mono (nhdsGT_le_nhdsNE _)
  have hL : ∀ᶠ h : ℝ in 𝓝[<] 0, h < 0 := self_mem_nhdsWithin
  have hR : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨x,hx,hx',hxx⟩ := (hm.and (hL.and (eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (sub_neg.mpr hl))))).exists
  obtain ⟨y,hy,hy',hyy⟩ := (hp.and (hR.and (eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (sub_pos.mpr hr))))).exists
  refine ⟨hb,hc,A+x,A+y,by linarith,by linarith,by linarith,by linarith,?_,?_⟩
  · exact sub_neg.mp (by simpa only [zero_mul] using (lt_div_iff_of_neg hx').mp hx)
  · exact sub_pos.mp (by simpa only [zero_mul] using (lt_div_iff₀ hy').mp hy)

private theorem pass {p : ℝ → ℝ} (hp : Continuous p)
    {x y z : ℝ} (h : x < y) (hl : z < p x) (hr : p y < z) :
    ∃ t ∈ Ioo x y, p t = z := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' h.le hp.continuousOn
    (show z ∈ Icc (p y) (p x) from ⟨hr.le,hl.le⟩)
  exact ⟨t,⟨ht.1.lt_of_ne (fun e => hl.ne' (e ▸ he : p x = z)),
    ht.2.lt_of_ne (fun e => hr.ne (e ▸ he : p y = z))⟩,he⟩

theorem Turns.triple {p : ℝ → ℝ} (ht : Turns p B A C) (hp : Continuous p) :
    Triple p B A C := by
  obtain ⟨hb,hc,t,s,ht,hta,has,hsc,hp₁,hp₂⟩ := ht
  obtain ⟨x,hx,he⟩ := pass hp ht hb hp₁
  obtain ⟨y,hy,hf⟩ := pass hp hsc hp₂ hc
  exact ⟨x,y,hx.1,hx.2.trans hta,has.trans hy.1,hy.2,he,hf⟩

#print axioms Turns
#print axioms Triple
#print axioms turns_of_rate
#print axioms Turns.triple

end ADM.Gowdy.VolumeUV
