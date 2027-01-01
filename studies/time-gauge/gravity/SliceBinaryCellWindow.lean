import SliceBinaryNarrow
import SliceBinaryDilation

/-! # Exact relative bandwidth threshold for uniform anomaly suppression -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace BinaryCell
open MeasureTheory Pair Shift Hardy
open Gowdy.Weyl (fourier)
variable {ι : Type*} {l : Filter ι} {B w : ι → ℝ} {A : Space → Space} {k : ℂ}

/-- Uniform error on spectral windows. Both endpoints can vary with
the regulator. In particular no smooth envelope is held fixed. -/
def Vanishes (A : Space → Space) (l : Filter ι) (B w : ι → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in l, ∀ x : Space, ‖x‖ = 1 →
    Supported (Icc (B i) (B i+w i)) (fourier (embed x)) → ‖A x‖ < ε

theorem necessary (hB : ∀ᶠ i in l, 0 < B i) (hw : ∀ᶠ i in l, 0 ≤ w i)
    (hk : k ≠ 0) (ha : ∀ ψ, A ψ = k • (Q-Q*Q) ψ) (hv : Vanishes A l B w) :
    Tendsto (fun i => w i / B i) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c,hc,hh⟩ := high_band (show 1 < 1+ε by linarith)
  filter_upwards [hv _ (mul_pos (norm_pos_iff.mpr hk) hc),hB,hw] with i hi hb hwi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hwi hb.le),div_lt_iff₀ hb]
  by_contra! hn
  obtain ⟨x,hx,hp,_,_,_,hl⟩ := hh _ hb
  have hm : Icc (B i) ((1+ε)*B i) ⊆ Icc (B i) (B i + w i) :=
    Icc_subset_Icc le_rfl (by linarith)
  have hf : Supported (Icc (B i) (B i+w i)) (fourier (embed x.val)) := by
    filter_upwards [hp] with r hr h
    exact hr (fun he => h (hm he))
  have hz := hi x.val hx hf
  rw [ha,norm_smul] at hz
  exact hz.not_ge (mul_le_mul_of_nonneg_left hl (norm_nonneg _))

theorem windows (hB : ∀ᶠ i in l, 0 < B i) (hw : ∀ᶠ i in l, 0 ≤ w i)
    (hk : k ≠ 0) (ha : ∀ ψ, A ψ = k • (Q-Q*Q) ψ) :
    Vanishes A l B w ↔ Tendsto (fun i => w i / B i) l (𝓝 0) := by
  refine ⟨necessary hB hw hk ha,?_⟩
  intro ht ε he
  have hh : Tendsto (fun i => ‖k‖ * Real.sqrt (2*(w i/B i))) l (𝓝 0) := by
    simpa using ((ht.const_mul 2).sqrt.const_mul ‖k‖)
  filter_upwards [hh.eventually (gt_mem_nhds he),hB,hw] with i hi hb hwi x hx hp
  rw [ha,norm_smul]
  exact (mul_le_mul_of_nonneg_left (narrow_sqrt hb hwi hx hp) (norm_nonneg k)).trans_lt hi
#print axioms necessary
#print axioms windows

end BinaryCell

end ADM.Slice
