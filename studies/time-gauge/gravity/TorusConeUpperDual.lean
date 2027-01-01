import TorusConeUpperMass

/-! # Control of every finite superposition in the physical three-wave span -/
noncomputable section
namespace ADM.Quantum.TorusCone.Upper
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open LatticeTT (freq TT tensor pol projectTT)
open TensorForm (Ray Forward forward_ne)
open ScaleTT (waveTrace waveMomentum)
open LatticeReduced (kineticCubic curvatureCubic dual stiffness)
open EinsteinVertex (vertex angular k₁ k₂ k₃ A₁ A₂ A₃ tt₁ tt₂ tt₃)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open TorusQuantum (Occ wave wave_card pure_wave global_sector model momentum momentum_zero Width)
open TorusForm (Block neutral_mem energy energy_ge column power power_pos mass)
open LatticeChart (Coord unitCoord Input Inside field field_scale)
open ScaleTT (WidthBound)
open HJ.TensorCubic.Window (pol_bound)
variable {S : Finset Site} {c s r : ℝ} {J : ℕ}

open ScaleTT (Mode Frame)
open Bargmann (weight weight_pos)

open HJ.TensorCubic.Shell (pairBound pair_sum)
open HJ.Flow.DeSitter.Torus (siteK siteK_pos)
variable {p : ℝ}

open TorusForm (sq read)

private theorem scalar_estimate (W : ℝ) (hw : 0 < W) (x v : ℂ) :
    ‖conj x * v‖ = Real.sqrt (W * ‖x‖^2) * Real.sqrt (‖v‖^2 / W) := by
  rw [norm_mul,RCLike.norm_conj,← Real.sqrt_mul (by positivity),
    show W * ‖x‖^2 * (‖v‖^2 / W) = (‖x‖ * ‖v‖)^2 by field_simp,
    Real.sqrt_sq (by positivity)]

theorem dual_le {α : Type} [Fintype α] (W : α → ℝ) (hw : ∀ i, 0 < W i)
    (V x : α → ℂ) (A : Finset α) (ha : ∀ i, x i ≠ 0 → i ∈ A) :
    ‖read V x‖ ≤ Real.sqrt (mass W V A) * Real.sqrt (sq W x) := by
  have ht : read V x = ∑ i ∈ A, conj (x i) * V i := by
    unfold TorusForm.read
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp [not_ne_iff.mp (mt (ha i) hi)]
  have hs : sq W x = ∑ i ∈ A, W i * ‖x i‖^2 := by
    unfold TorusForm.sq
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp [not_ne_iff.mp (mt (ha i) hi)]
  rw [ht,hs,mass,mul_comm]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_congr (s₁:=A) rfl (fun i _ => scalar_estimate _ (hw i) (x i) (V i))]
  exact Real.sum_sqrt_mul_sqrt_le _ (fun i => mul_nonneg (hw i).le (sq_nonneg _))
    (fun i => div_nonneg (sq_nonneg _) (hw i).le)

theorem bounded (r d : ℝ) (hd : 0 < d) (hp : 7 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Finset Site} {J : ℕ} (b : Frame), b.unit = d → Matched b r S →
    ∀ (ρ : Width) {c : ℝ} (hc : c ≠ 0) (x : Block S J → ℂ),
    (∀ μ, x μ ≠ 0 → Pure μ.val) →
    ‖read (column b ρ hc r) x‖ ≤ C * Real.sqrt (sq (power p) x) := by
  classical
  obtain ⟨C,hC,h⟩ := uniform_mass r d hd hp
  refine ⟨Real.sqrt C,by positivity,?_⟩
  intro S J b hb hw ρ c hc x hx
  let A := Finset.univ.filter fun μ => x μ ≠ 0
  have hA (μ : Block S J) (he : μ ∈ A) := hx μ (Finset.mem_filter.mp he).2
  refine (dual_le _ (power_pos p) _ _ A (fun μ he => Finset.mem_filter.mpr
    ⟨Finset.mem_univ μ,he⟩)).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (h b hb hw ρ hc A hA)) (Real.sqrt_nonneg _)

#print axioms dual_le
#print axioms bounded

end ADM.Quantum.TorusCone.Upper
