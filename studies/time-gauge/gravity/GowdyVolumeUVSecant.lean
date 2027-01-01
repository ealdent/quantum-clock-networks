import GowdyHistoryTangent
import GowdyVolumeUVFrozenSelf
import GowdyVolumeUVWeighted

/-! # Every strong physical derivative satisfies the instantaneous operator equation -/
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

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}


theorem direct_secant {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : ℝ → Kin E} {Y : ℝ → ℝ → E} (he : ∀ t : ℝ, ∀ᵐ k : ℝ, X t k = Y t k)
    (h : DifferentiableAt ℝ X a) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[≠] a) ∧
      ∀ᵐ k : ℝ, Tendsto (fun n => (u n-a)⁻¹ • (Y (u n) k - Y a k))
        atTop (𝓝 (deriv X a k)) := by
  have hs := hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt
  obtain ⟨u,hu,hl⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae'
  have hh : ∀ᵐ k : ℝ, ∀ n : ℕ, slope X a (u n) k = (u n-a)⁻¹ • (Y (u n) k - Y a k) := by
    refine ae_all_iff.mpr fun n => ?_
    simp only [slope_def_module]
    filter_upwards [Lp.coeFn_smul (u n-a)⁻¹ (X (u n)-X a),Lp.coeFn_sub (X (u n)) (X a),
      he (u n),he a] with k h₁ h₂ h₃ h₄
    rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄]
  refine ⟨u,hu,?_⟩
  filter_upwards [hl,hh] with k ht h₀ using ht.congr h₀

theorem wave_self (s a : ℝ) (v : Radiation) (k : ℝ) :
    wave s a v a k = v := by simp [wave,phase_zero,smoothTower_self]

theorem row_secant (s a : ℝ) (hk : k ≠ 0)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[≠] a)) {x v : Radiation}
    (hv : Tendsto (fun n => (t n-a)⁻¹ • (wave s a x (t n) k - x)) atTop (𝓝 v)) :
    (x,Complex.I • v) ∈ rowGraph s k a := by
  let H := (rowGraph s k a).toLinearPMap
  have hg : H.graph = rowGraph s k a :=
    VolumeUVGraph.symmetric_eq _ (rowGraph_dense s a hk) (rowGraph_symmetric s a hk)
  have hd : Dense (H.domain : Set Radiation) := by
    refine (rowGraph_dense s a hk).mono ?_
    intro y hy
    rw [SetLike.mem_coe,LinearPMap.mem_domain_iff,hg]
    exact hy
  let U (b : ℝ) := phased (k * (s*b-s*a)) (smoothTower k a b)
  rw [← hg]
  exact History.tangent_graph H (Frozen.fibre_selfAdjoint s a hk) hd (rowPairs s k a)
    hg.symm a U (fun y => wave_self s a y k) (fun _ _ => rowPairs_launch hk) ht hv

theorem differentiable_row_at {x : State}
    (hd : DifferentiableAt ℝ (orbit s a x) a) :
    (x,Complex.I • deriv (orbit s a x) a) ∈ instantaneous s a := by
  obtain ⟨t,ht,he⟩ := direct_secant (Y := fun b k => wave s a (x k) b k)
    (fun b => inFrame_ae (fun q => s*q) a b x) hd
  have hne : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  apply instantaneous_mem.mpr
  filter_upwards [he,hne,Lp.coeFn_smul Complex.I (deriv (orbit s a x) a)] with k hy hk hi
  rw [hi,Pi.smul_apply]
  simp only [wave_self] at hy
  exact row_secant s a hk ht hy

theorem differentiable_row {x : State}
    (hd : DifferentiableAt ℝ (orbit s a x) b) :
    (orbit s a x b,Complex.I • deriv (orbit s a x) b) ∈ instantaneous s b := by
  have h : DifferentiableAt ℝ (orbit s b (orbit s a x b)) b := by rw [orbit_restart]; exact hd
  simpa only [orbit_restart] using differentiable_row_at h

theorem rowData_eq (s a : ℝ) : rowData s a = allData s a := by
  ext x
  rw [mem_rowData,mem_allData]
  exact ⟨fun h => h.1,fun h => ⟨h,fun b => differentiable_row (h b)⟩⟩

#print axioms direct_secant
#print axioms wave_self
#print axioms row_secant
#print axioms differentiable_row_at
#print axioms differentiable_row
#print axioms rowData_eq

end ADM.Gowdy.VolumeUV
