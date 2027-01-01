import GraphKinematicsDominated

/-! # Weak closability kills a dominated sample correlation -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Mode
def average (u : ℕ → Lp ℂ 2 μ) (n : ℕ) :=
  (n:ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k

theorem average_ae (u : ℕ → Lp ℂ 2 μ) (n : ℕ) :
    ∀ᵐ z ∂μ, average u n z = Marker.mean (fun i => u i z) n := by
  have hp (m : ℕ) : ∀ᵐ z ∂μ, (∑ k ∈ Finset.range m, u k) z =
      ∑ k ∈ Finset.range m, u k z := by
    induction m with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty]
      exact Lp.coeFn_zero _ _ _
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      filter_upwards [ih,Lp.coeFn_add (∑ k ∈ Finset.range m,u k) (u m)] with z hz h
      rw [h,Pi.add_apply,hz]
  filter_upwards [hp n,Lp.coeFn_smul (n:ℝ)⁻¹ (∑ k ∈ Finset.range n,u k)] with z hz h
  rw [average,h,Pi.smul_apply,hz]
  rfl

theorem average_inner (u : ℕ → Lp ℂ 2 μ) (p : Lp ℂ 2 μ) (n : ℕ) :
    ⟪p,average u n⟫_ℂ = Marker.mean (fun k => ⟪p,u k⟫_ℂ) n := by
  simp only [average,Marker.mean,←Complex.coe_smul,inner_smul_right,inner_sum,smul_eq_mul]

end Mode
namespace Positions.Variation
variable {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    {s : Positions D (Lp ℂ 2 μ)} {q : Tensor D} {W : s.Potential} {H : s.Operator}
    {x : Lp ℂ 2 μ} {d : D → Lp ℂ 2 μ} (v : s.Variation q W x d)
include v

theorem mean_zero (h : s.Develops q W H) (hx : s.Accepts H x) {f : ℕ → D}
    (hv : ∀ p, Tendsto (fun n => s.J (p * f n)) atTop (𝓝 0))
    {B : Ω → ℝ} (hB : MemLp B 2 μ)
    (hc : ∀ n, ∀ᵐ z ∂μ, ‖d (f n) z‖ ≤ B z)
    {Y : Ω → ℂ}
    (ht : ∀ᵐ z ∂μ, Tendsto (Marker.mean (fun n => d (f n) z)) atTop (𝓝 (Y z))) :
    ∀ᵐ z ∂μ, Y z = 0 := by
  let u (n : ℕ) := d (f n)
  have ha : ∀ᵐ z ∂μ, ∀ n, Mode.average u n z = Marker.mean (fun i => u i z) n :=
    ae_all_iff.mpr (Mode.average_ae u)
  have h₁ : ∀ n, ∀ᵐ z ∂μ, ‖Mode.average u n z‖ ≤ B z := by
    intro n
    filter_upwards [ha,ae_all_iff.mpr hc] with z hz h₀
    rw [hz]
    exact Marker.mean_bound ((norm_nonneg _).trans (h₀ 0)) h₀ n
  have h₂ : ∀ᵐ z ∂μ, Tendsto (fun n => Mode.average u n z) atTop (𝓝 (Y z)) := by
    filter_upwards [ht,ha] with z hz h₀
    exact hz.congr' (Eventually.of_forall fun n => (h₀ n).symm)
  obtain ⟨y,he,hy⟩ := Mode.dominated hB h₁ h₂
  have h₃ : y = 0 := by
    apply s.toTests.ext
    intro a
    have hh := (v.weak h hx hv a).cesaro_smul
    have hu : Tendsto (fun n => ⟪s.J a,Mode.average u n⟫_ℂ) atTop (𝓝 0) := by
      simp only [Mode.average_inner]
      exact hh
    rw [←inner_conj_symm,tendsto_nhds_unique
      ((tendsto_const_nhds (x:=s.J a)).inner hy) hu,map_zero,inner_zero_left]
  subst y
  filter_upwards [he,(Lp.coeFn_zero ℂ 2 μ)] with z hz h₀
  exact hz.symm.trans h₀

end Positions.Variation
#print axioms Mode.average_ae
#print axioms Positions.Variation.mean_zero
end ADM.GraphKinematics
