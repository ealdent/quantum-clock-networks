import TorusConeJets

/-! # A large matrix entry with one mode in each specified support -/
noncomputable section
namespace ADM.Quantum.TorusCone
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

open Bargmann
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (M : Multiset ι → ℂ) (x y z : ι → ℂ)

theorem coupled_le {B : ℝ}
    (hm : ∀ i j k, x i ≠ 0 → y j ≠ 0 → z k ≠ 0 → ‖M ↑[i,j,k]‖ ≤ B) :
    ‖coupled M x y z‖ ≤ (∑ i, ‖x i‖)*(∑ i, ‖y i‖)*(∑ i, ‖z i‖) * Real.sqrt 6 * B := by
  calc
    ‖coupled M x y z‖ ≤ ∑ i, ∑ j, ∑ k, ‖x i‖ * ‖y j‖ * ‖z k‖ * Real.sqrt 6 * B := by
      apply norm_sum_le_of_le
      intro i _
      apply norm_sum_le_of_le
      intro j _
      apply norm_sum_le_of_le
      intro k _
      by_cases hi : x i = 0
      · simp [hi]
      by_cases hj : y j = 0
      · simp [hj]
      by_cases hk : z k = 0
      · simp [hk]
      simp only [norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (weight_pos _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (ScaleTT.Triple.weight_three i j k) (by positivity))
        (hm i j k hi hj hk) (norm_nonneg _) (by positivity)
    _ = _ := by simp only [← Finset.sum_mul,← Finset.mul_sum]

theorem supported_max (hn : coupled M x y z ≠ 0) :
    ∃ i j k, x i ≠ 0 ∧ y j ≠ 0 ∧ z k ≠ 0 ∧
      ‖coupled M x y z‖ ≤ (∑ i, ‖x i‖)*(∑ i, ‖y i‖)*(∑ i, ‖z i‖) *
        Real.sqrt 6 * ‖M ↑[i,j,k]‖ := by
  classical
  obtain ⟨a,ha⟩ : ∃ i, x i ≠ 0 := by by_contra! h; exact hn (by simp [coupled,h])
  obtain ⟨b,hb⟩ : ∃ j, y j ≠ 0 := by by_contra! h; exact hn (by simp [coupled,h])
  obtain ⟨c,hc⟩ : ∃ k, z k ≠ 0 := by by_contra! h; exact hn (by simp [coupled,h])
  let A := Finset.univ.filter fun t : ι × ι × ι => x t.1 ≠ 0 ∧ y t.2.1 ≠ 0 ∧ z t.2.2 ≠ 0
  have hu : A.Nonempty := ⟨(a,b,c),by simp [A,ha,hb,hc]⟩
  obtain ⟨⟨i,j,k⟩,hijk,hm⟩ := Finset.exists_max_image A
    (fun t => ‖M ↑[t.1,t.2.1,t.2.2]‖) hu
  obtain ⟨hi,hj,hk⟩ := (Finset.mem_filter.mp hijk).2
  exact ⟨i,j,k,hi,hj,hk,coupled_le M x y z
    (fun a b c ha hb hc => hm (a,b,c) (by simp [A,ha,hb,hc]))⟩

theorem supported_sq {D : ℝ}
    (hx : (∑ i, ‖x i‖)^2 ≤ D) (hy : (∑ i, ‖y i‖)^2 ≤ D) (hz : (∑ i, ‖z i‖)^2 ≤ D)
    (hn : coupled M x y z ≠ 0) :
    ∃ i j k, x i ≠ 0 ∧ y j ≠ 0 ∧ z k ≠ 0 ∧
      ‖coupled M x y z‖^2 ≤ 6 * D^3 * ‖M ↑[i,j,k]‖^2 := by
  obtain ⟨i,j,k,hi,hj,hk,hb⟩ := supported_max M x y z hn
  have hD := (sq_nonneg _).trans hx
  refine ⟨i,j,k,hi,hj,hk,(pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_⟩
  rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [mul_comm 6,pow_succ D 2,sq D]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul hx hy (sq_nonneg _) hD) hz (sq_nonneg _) (mul_self_nonneg D)) (by norm_num)

#print axioms supported_sq

end ADM.Quantum.TorusCone
