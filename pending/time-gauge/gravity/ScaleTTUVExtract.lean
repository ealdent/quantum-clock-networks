import ScaleTTUVContraction
import ScaleTTUVDirection

/-! # Quantitative vacuum-to-triple extraction on a fixed six-site shell -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeChart Bargmann
open LatticeTT (freq pol TT)
open EinsteinVertex (A₁ A₂ A₃ norm₁ norm₂ norm₃ tt₁ tt₂ tt₃)
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 970000


open LatticeReduced (kineticCubic curvatureCubic dual)

variable {n : ℕ} (hn : 0 < n) {S : Finset Site} (hS : waveSites n hn ⊆ S)
  {s c r : ℝ} (b : Frame) (u : LatticeChart.Chart S s c)

/-- A nonzero value of the full cubic on the unit wave gives a quantitative
entry supported in the shell. No matching condition on the frame is needed. -/
theorem matrix_wave_bound (h : Inside s u.t ((r,0,0) : Input S))
    {W E : ℝ} (hW : ∀ i ∈ waveSites n hn, b.width i ≤ W)
    (he : E ≠ 0)
    (hv : let x := waveCoord hn hS 1 1 1
          kineticCubic (field x) (dual r (field (waveMomentum b x))) +
            curvatureCubic (field x) = E) :
    ∃ μ : Occ S, μ.card = 3 ∧ (∀ i ∈ μ, i.1.val ∈ waveSites n hn) ∧
      (3 / 4 * Real.exp r * E)^2 ≤ 6 * (3 * Real.sqrt 2 * W / b.unit)^6 * ‖matrix b u r μ 0‖^2 := by
  let x := waveCoord hn hS 1 1 1
  let z := b.metricDirection x
  let M := fun μ => matrix b u r μ 0
  have hc : Triple.contraction z M = ↑(-(3 / 4) * Real.exp r * E : ℝ) := by
    have ht := triple_matrix_contraction b u h x (waveMomentum b x) (fun _ _ => rfl)
    change kineticCubic (field x) (dual r (field (waveMomentum b x))) + curvatureCubic (field x) = E at hv
    rw [ht,hv]
    push_cast
    ring
  have hnz : Triple.contraction z M ≠ 0 := by
    rw [hc,Complex.ofReal_ne_zero]
    exact mul_ne_zero (by have ha := Real.exp_pos r; positivity) he
  obtain ⟨i,j,k,hi,hj,hk,hmax⟩ := Triple.supported_max z M hnz
  refine ⟨↑[i,j,k],by simp,?_,?_⟩
  · intro d hd
    simp only [Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact b.metric_wave_supported hn hS _ hi
    · exact b.metric_wave_supported hn hS _ hj
    · exact b.metric_wave_supported hn hS _ hk
  have hz : ∑ j, ‖z j‖ ≤ 3 * Real.sqrt 2 * W / b.unit := b.metric_norm_wave hn hS hW
  have hp := pow_le_pow_left₀ (show 0 ≤ ∑ j, ‖z j‖ by positivity) hz 3
  have ht := hmax.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _)) (norm_nonneg _))
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [hc,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,mul_pow,mul_pow,mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)] at hs
  change _ ≤ _ * ‖M ↑[i,j,k]‖ ^ 2
  convert hs using 1 <;> ring

#print axioms matrix_wave_bound
end ADM.Quantum.ScaleTT
