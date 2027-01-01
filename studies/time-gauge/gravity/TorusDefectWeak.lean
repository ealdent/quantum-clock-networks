import TorusDefectSeparation

/-! # A charge at infinity gives a selection rule for bounded observables -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite (End)
variable {ψ φ : ℝ → ↥neutral} {j : I} {q v : ℝ}
    {B : ℝ → End}

theorem Escaped.eigen (ht : Escaped ψ j q) (hu : ∀ h > 0, ‖ψ h‖ = 1) (θ : ℝ) :
    Tendsto (fun p => ‖probe p.1 j θ p.2 (ψ p.2) - exponential θ q • ψ p.2‖)
      limitFilter (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let M := |θ|+1
  have hm : 0 < M := by unfold M; positivity
  filter_upwards [ht (ε/2/M) (by positivity) (ε^2/16) (by positivity),
    small_h.eventually self_mem_nhdsWithin] with p hp hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact hp.probe_error (hu p.2 hh) he (le_of_eq (mul_div_cancel₀ _ hm.ne')) le_rfl
    (le_add_of_nonneg_right zero_le_one)

def deviation (j : I) (B : ℝ → End) (θ : ℝ) (p : Finset Site × ℝ) :=
  ‖probe p.1 j θ p.2 * B p.2 - B p.2 * probe p.1 j θ p.2‖

structure Regular (j : I) (B : ℝ → End) : Prop where
  bounded : ∃ C, ∀ᶠ h in 𝓝[>] (0:ℝ), ‖B h‖ ≤ C
  small : ∀ θ : ℝ, Tendsto (deviation j B θ) limitFilter (𝓝 0)

theorem Regular.decouple (hb : Regular j B)
    (hu : ∀ h > 0, ‖ψ h‖ = 1) (hv : ∀ h > 0, ‖φ h‖ = 1)
    (hp : Escaped ψ j q) (hq : Escaped φ j v) (hne : q ≠ v) :
    Tendsto (fun h => ⟪ψ h,B h (φ h)⟫_ℂ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb.bounded
  obtain ⟨θ,hθ⟩ := not_forall.mp (mt exponential_separates hne)
  let d := ‖exponential θ v - exponential θ q‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hθ))
  have he := (((((hq.eigen hv θ).const_mul C).add (hb.small θ)).add
    ((hp.eigen hu θ).mul_const C)).div_const d)
  rw [mul_zero,add_zero,zero_mul,add_zero,zero_div] at he
  have H : Tendsto (fun p => ‖⟪ψ p.2,B p.2 (φ p.2)⟫_ℂ‖) limitFilter (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
    filter_upwards [small_h.eventually hC,small_h.eventually self_mem_nhdsWithin] with p hc hh
    rw [le_div_iff₀ hd,mul_comm]
    have h := inequality (rotation (omitted p.1 j) (θ*p.2)) (B p.2)
      (hu p.2 hh) (hv p.2 hh) (exponential_norm θ q) (exponential θ v)
    exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
      le_rfl) (mul_le_mul_of_nonneg_left hc (norm_nonneg _)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  intro U hU
  obtain ⟨_,hy⟩ := (eventually_curry_iff.mp (H.eventually hU)).exists
  exact hy

#print axioms Escaped.eigen
#print axioms Regular.decouple

end ADM.Quantum.TorusAtlas.Clip.Defect
