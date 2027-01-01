import EinsteinLoopSites

/-! # Radial moments of the two independent soft legs -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


def invK (a : Site) := (siteK a)⁻¹

theorem invK_pos (a : Site) : 0 < invK a := inv_pos.mpr (siteK_pos _)

theorem radial_sums (N : ℕ) :
    (∑ a ∈ sites N, invK a) ≤ 1000 * (N:ℝ)^2 ∧
    (∑ a ∈ sites N, invK a ^ 2) ≤ 1000 * (N:ℝ) := by
  classical
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N = 0
    · simp [hN,sites_zero]
    have hn : 0 < N := Nat.pos_of_ne_zero hN
    let m := N / 2
    have hm : m < N := Nat.div_lt_self hn (by norm_num)
    have hnm : 2 * m ≤ N ∧ N ≤ 2 * m + 1 := by unfold m; omega
    have hle : 2 * (m:ℝ) ≤ N ∧ (N:ℝ) ≤ 2 * m + 1 := by exact_mod_cast hnm
    have np : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
    let U := sites N \ sites m
    have hs : sites m ⊆ sites N := sites_mono hm.le
    have hc : (U.card : ℝ) ≤ 54 * (N:ℝ)^3 :=
      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans (sites_count hn)
    have hK (a : Site) (ha : a ∈ U) : invK a * N ≤ 3 := by
      have hm' : (m:ℝ) < siteK a := lt_of_not_ge (fun hh =>
        (Finset.mem_sdiff.mp ha).2 (mem_sites.mpr hh))
      have hk : 1 ≤ siteK a := TensorForm.K_ge_one (idx a 0)
      rw [invK,inv_mul_le_iff₀ (siteK_pos a)]
      linarith only [hk,hle.2,hm']
    have h₁ : (∑ a ∈ U, invK a) ≤ 162 * (N:ℝ)^2 := by
      apply (mul_le_mul_iff_left₀ np).mp
      rw [Finset.sum_mul]
      refine (Finset.sum_le_card_nsmul U _ 3 hK).trans ?_
      rw [nsmul_eq_mul]; linarith
    have h₂ : (∑ a ∈ U, invK a ^ 2) ≤ 486 * N := by
      apply (mul_le_mul_iff_left₀ (pow_pos np 2)).mp
      rw [Finset.sum_mul]
      have he (a : Site) (ha : a ∈ U) : invK a^2 * (N:ℝ)^2 ≤ 9 := by
        rw [← mul_pow,show (9:ℝ)=3^2 by norm_num]
        exact pow_le_pow_left₀ (mul_nonneg (invK_pos a).le np.le) (hK a ha) _
      refine (Finset.sum_le_card_nsmul U _ 9 he).trans ?_
      rw [nsmul_eq_mul]; linarith
    obtain ⟨ha,hb⟩ := ih m hm
    constructor
    · rw [← Finset.sum_sdiff hs]
      refine (add_le_add h₁ ha).trans ?_
      nlinarith only [pow_le_pow_left₀ (by positivity) hle.1 2,sq_nonneg (N:ℝ)]
    · rw [← Finset.sum_sdiff hs]
      exact (add_le_add h₂ hb).trans (by linarith)

def legWeight (a b : Site) := invK a ^ 2 * invK b + invK a * invK b ^ 2

theorem leg_nonneg (a b : Site) : 0 ≤ legWeight a b := by
  have := invK_pos a
  have := invK_pos b
  unfold legWeight; positivity

abbrev PairKey := (Site × Site) × Fin 2

def keyWeight (x : PairKey) := legWeight x.1.1 x.1.2

theorem key_sum (N : ℕ) :
    (∑ x ∈ ((sites N ×ˢ sites N) ×ˢ (Finset.univ : Finset (Fin 2))), keyWeight x)
      ≤ 4000000 * (N:ℝ)^3 := by
  rw [Finset.sum_product]
  simp only [keyWeight,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,← Finset.mul_sum]
  rw [Finset.sum_product]
  simp only [legWeight,Finset.sum_add_distrib]
  rw [← Finset.sum_mul_sum,← Finset.sum_mul_sum]
  obtain ⟨h₁,h₂⟩ := radial_sums N
  have h₃ : 0 ≤ ∑ a ∈ sites N, invK a := Finset.sum_nonneg fun _ _ => (invK_pos _).le
  have h₄ : 0 ≤ ∑ a ∈ sites N, invK a^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ 2 * (1000 * N * (1000 * (N:ℝ)^2) + (1000 * (N:ℝ)^2) * (1000 * N)) := by
      gcongr
    _ = _ := by ring

#print axioms radial_sums
#print axioms key_sum
end ADM.Quantum.HJ.TensorCubic.Loop
