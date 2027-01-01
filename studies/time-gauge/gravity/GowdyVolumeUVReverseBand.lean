import GowdyVolumeUVReverseMesh

/-! # Every nondegenerate signed-momentum interval and every threshold -/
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

open Set
open scoped ENNReal

theorem packet_exists {l u : ℝ} (h : l < u) :
    ∃ f : Weyl.H, ‖f‖ = 1 ∧ ∀ᵐ k : ℝ, k ∉ Icc l u → f k = 0 := by
  have hm : MeasurableSet (Icc l u) := measurableSet_Icc
  have hv : volume (Icc l u) ≠ ⊤ := by rw [Real.volume_Icc]; finiteness
  let y : Weyl.H := indicatorConstLp 2 hm hv (1:ℂ)
  have hp : 0 < ‖y‖ := by
    rw [show y = indicatorConstLp 2 hm hv (1:ℂ) from rfl, norm_indicatorConstLp
      (by norm_num) (by norm_num),measureReal_def,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h.le),norm_one,one_mul]
    exact Real.rpow_pos_of_pos (sub_pos.mpr h) _
  refine ⟨‖y‖⁻¹ • y,by rw [norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne'],?_⟩
  filter_upwards [Lp.coeFn_smul ‖y‖⁻¹ y,
    indicatorConstLp_coeFn (p := 2) (hs := hm) (hμs := hv) (c := (1:ℂ))] with k hk hy he
  rw [hk,Pi.smul_apply]
  unfold y
  rw [hy,indicator_of_notMem he,smul_zero]

theorem start_right {S : Set ℝ} {f : Weyl.H} (hf : ‖f‖ = 1)
    (hs : ∀ᵐ k : ℝ, k ∉ S → f k = 0) (c : ℝ) :
    ∃ g : Weyl.H, ‖g‖ = 1 ∧ (∀ᵐ k : ℝ, k ∉ S → g k = 0) ∧ cdf (tensor g Ω) c < 1/2 := by
  obtain ⟨a,ha⟩ := ((cdf_bot (tensor f Ω)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  refine ⟨Weyl.W 0 (c-a) f, ((Weyl.W _ _).norm_map _).trans hf,?_,?_⟩
  · filter_upwards [Weyl.W_ae 0 (c-a) f,hs] with k h h' he
    rw [h,Weyl.action,sub_zero,h' he,mul_zero]
  rw [← ArealFourier.W_tensor,cdf_shift,sub_sub_cancel]
  exact ha

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ}
  {S : Set ℝ} {K v l u : ℝ} {f : Weyl.H}

theorem Realizes.mesh (h : Realizes U L) (hS : ∀ k ∈ S, |k| ≤ K)
    (hf : ‖f‖ = 1) (hs : ∀ᵐ k : ℝ, k ∉ S → f k = 0) (A c : ℝ) (hv : 0 ≤ v) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Reversal (fromTime U A) S c v n (D*n) := by
  obtain ⟨g,hg,hgs,hgc⟩ := start_right hf hs c
  obtain ⟨C,hC,hstep⟩ := h.short A K
  have hb : ∀ᵐ k : ℝ, K < |k| → g k = 0 :=
    hgs.mono fun k hk h' => hk (fun hm => (hS k hm).not_gt h')
  have ht : Tendsto (fun D : ℕ => (v+2*C)/(D:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually_lt_const
    (show (0:ℝ) < 1/2 by norm_num)] with D hd ht'
  exact h.gain hC.le hstep hb hgs hg hv hd (by linarith only [ht',hgc])

theorem Realizes.mesh_interval (h : Realizes U L) (hlu : l < u) (A c : ℝ) (hv : 0 ≤ v) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Reversal (fromTime U A) (Icc l u) c v n (D*n) := by
  obtain ⟨g,hg,hs⟩ := packet_exists hlu
  refine h.mesh (K := max |l| |u|) ?_ hg hs A c hv
  intro k hk
  exact abs_le.mpr ⟨(neg_le_neg ((le_max_left |l| |u|))).trans
    ((neg_abs_le l).trans hk.1),hk.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

#print axioms packet_exists
#print axioms start_right
#print axioms Realizes.mesh
#print axioms Realizes.mesh_interval

end ADM.Gowdy.VolumeUV
