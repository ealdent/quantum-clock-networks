import SliceContinuousRealizationBase

/-! # Genuine finite-support actions on the entire sampled common test space -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Filter Sample
open Sample.Binary (site)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
variable {Ω ι E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Ω → Frame} {A : Surface} {l : Cov} {P : ι → Op E} {D : Readout Ω E}

namespace Realization
variable (σ : ι → Ω) (i₀ : ι) (h : ℝ)
  (hD : ∀ p : C(Ω,ℝ), D.avg p = Cone.weighted Finset.univ P (fun i => p (σ i)))

include hD in
theorem gen_along {N : X → ℝ} (hn : Regular site ℝ N)
    (Ψ : ↥(domain (Multi.chart (F ∘ σ) i₀) site E))
    (ha : Admissible F A) {p : C(Ω,ℝ)} {v : E}
    (hd : Along Ψ.val A (fun ξ => deform (F ξ) N 0 A) p v) :
    (Multi.gen (F ∘ σ) i₀ P h hn (regular_zero site) Ψ).val A =
      (-Complex.I * (h:ℂ)) • D.avg p v := by
  rw [Multi.gen_apply,hD]
  simp only [Submodule.coe_sum,Finset.sum_apply,post_apply,Cone.weighted,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change P i ((-Complex.I * (h:ℂ)) • delta (Multi.chart (F ∘ σ) i₀) site
    (deform (F (σ i)) N 0) Ψ.val A) = _
  rw [delta_at (common_good ha σ i₀),vary,(hd (σ i)).deriv,map_smul,
    ← Complex.coe_smul,map_smul]

include hD in
theorem raised_along (l : Cov)
    (Ψ : ↥(domain (Multi.chart (F ∘ σ) i₀) site E))
    (ha : Admissible F A) {p : C(Ω,ℝ)} {v : E}
    (hd : Along Ψ.val A (fun ξ => compose (F ξ) 1 0 l 0 A) p v) :
    (Multi.raised (F ∘ σ) i₀ P h (regular_one site) (regular_zero site) (reg l)
      (regular_zero site) Ψ).val A = (h:ℂ)^2 • D.avg p v := by
  rw [Multi.raised_apply,hD]
  simp only [Submodule.coe_sum,Finset.sum_apply,post_apply,Cone.weighted,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change P i ((Complex.I * (h:ℂ)) • (-Complex.I * (h:ℂ)) • delta
    (Multi.chart (F ∘ σ) i₀) site (compose (F (σ i)) 1 0 l 0) Ψ.val A) = _
  have he : (Complex.I * (h:ℂ)) * (-Complex.I * (h:ℂ)) = (h:ℂ)^2 := by
    calc
      _ = -Complex.I^2 * (h:ℂ)^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [delta_at (common_good ha σ i₀),vary,(hd (σ i)).deriv,smul_smul,he,map_smul,
    ← Complex.coe_smul,map_smul]

include hD in
theorem acts (F : Ω → Frame) (l : Cov) :
    Acts F D l h 0 (domain (Multi.chart (F ∘ σ) i₀) site E)
      (Multi.gen (F ∘ σ) i₀ P h (regular_one site) (regular_zero site))
      (Multi.gen (F ∘ σ) i₀ P h (reg l) (regular_zero site))
      (Multi.raised (F ∘ σ) i₀ P h (regular_one site) (regular_zero site)
        (reg l) (regular_zero site)) where
  probe := mark_mem _
  unit Ψ _ ha _ _ hd := by
    rw [Pi.zero_apply,ContinuousLinearMap.zero_apply,add_zero]
    exact gen_along σ i₀ h hD (regular_one site) Ψ ha hd
  pulse Ψ _ ha _ _ hd := gen_along σ i₀ h hD (reg l) Ψ ha hd
  raised Ψ _ ha _ _ hd := raised_along σ i₀ h hD l Ψ ha hd

#print axioms gen_along
#print axioms raised_along
#print axioms acts
end Realization
end ADM.Slice.ContinuousMeter
