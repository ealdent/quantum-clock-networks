import TorusCone
import ScaleTTWidthTrace
import TensorCubicPlane

/-! # A quadratic bound for arbitrary real quadratures, including repeated waves -/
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

open LocalHessian (sine cosine sine_eval cosine_eval)
open EinsteinVertex (ordered ordered_mode)
variable {p q k : Wave} {A B C : Tensor ℝ} {a d e D L : ℝ}

private theorem mean_le (f : R) (h : ∀ x, eval x f ≤ 1) : avg f ≤ 1 := by
  by_contra! he
  have hp := avg_pos (avg f • (1 : R) - f) (fun x => by
    rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one]
    exact sub_pos.mpr ((h x).trans_lt he))
  rw [map_sub,map_smul,avg_one,smul_eq_mul,mul_one,sub_self] at hp
  exact lt_irrefl _ hp

private theorem mean_bound (p q k : Wave) (a d e : ℝ) :
    |avg (sine p a * cosine q d * cosine k e)| ≤ 1 := by
  let f := sine p a * cosine q d * cosine k e
  have h (x : Point) : |eval x f| ≤ 1 := by
    dsimp only [f]
    rw [map_mul,map_mul,sine_eval,cosine_eval,cosine_eval,abs_mul,abs_mul]
    exact mul_le_one₀ (mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _)
      (Real.abs_cos_le_one _)) (abs_nonneg _) (Real.abs_cos_le_one _)
  have hp := mean_le (-f) fun x => by rw [map_neg]; exact (neg_le_abs _).trans (h x)
  rw [map_neg] at hp
  exact abs_le.mpr ⟨neg_le.mp hp,mean_le f fun x => (le_abs_self _).trans (h x)⟩

private theorem tensor_bound (hp : ‖A‖ ≤ 2) : WidthBound (tensor p A a) 2 := by
  intro x i j
  have h := (norm_le_pi_norm (A i) j).trans ((norm_le_pi_norm A i).trans hp)
  rw [Real.norm_eq_abs] at h
  simp only [tensor,map_smul,smul_eq_mul,sine_eval,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans h

private theorem ordered_bound (hd : ∀ U V W : Tensor ℝ, ‖U‖ ≤ 2 → ‖V‖ ≤ 2 → ‖W‖ ≤ 2 →
    ∀ (t : ℝ) (m n : Wave), 0 < t → freq m ≤ t → freq n ≤ t →
      |EinsteinVertex.factor U V W m n| ≤ D*t^2)
    (hA : ‖A‖ ≤ 2) (hB : ‖B‖ ≤ 2) (hC : ‖C‖ ≤ 2) (hl : 0 < L)
    (hq : freq q ≤ L) (hk : freq k ≤ L) (p : Wave) (a d e : ℝ) :
    |ordered (tensor p A a) (tensor q B d) (tensor k C e)| ≤ D*L^2 := by
  rw [ordered_mode,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (mean_bound _ _ _ _ _ _)).trans
    (hd _ _ _ hA hB hC _ _ _ hl hq hk)

theorem vertex_bound : ∃ D : ℝ, 0 < D ∧ ∀ (p q k : Wave) (A B C : Tensor ℝ)
    (a d e L : ℝ), ‖A‖ ≤ 2 → ‖B‖ ≤ 2 → ‖C‖ ≤ 2 → 0 < L →
    freq p ≤ L → freq q ≤ L → freq k ≤ L →
    |vertex (tensor p A a) (tensor q B d) (tensor k C e) +
      L^2/2 * waveTrace (tensor p A a) (tensor q B d) (tensor k C e)| ≤ D*L^2 := by
  obtain ⟨D,hD,h⟩ := HJ.TensorCubic.Window.factor_bound
  refine ⟨6*D+108,by positivity,fun p q k A B C a d e L hA hB hC hl hp hq hk => ?_⟩
  have h₁ := ordered_bound h hA hB hC hl hq hk p a d e
  have h₂ := ordered_bound h hA hC hB hl hk hq p a e d
  have h₃ := ordered_bound h hB hA hC hl hp hk q d a e
  have h₄ := ordered_bound h hB hC hA hl hk hp q d e a
  have h₅ := ordered_bound h hC hA hB hl hp hq k e a d
  have h₆ := ordered_bound h hC hB hA hl hq hp k e d a
  have h₇ := WidthBound.trace (tensor_bound (p:=p) (a:=a) hA)
    (tensor_bound (p:=q) (a:=d) hB) (tensor_bound (p:=k) (a:=e) hC)
  have t := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have t := (abs_add_le _ _).trans (add_le_add t h₃)
  have t := (abs_add_le _ _).trans (add_le_add t h₄)
  have t := (abs_add_le _ _).trans (add_le_add t h₅)
  have t := (abs_add_le _ _).trans (add_le_add t h₆)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by positivity : 0 < L^2 / 2)]
  exact (add_le_add t (mul_le_mul_of_nonneg_left h₇ (by positivity))).trans_eq (by ring)

#print axioms vertex_bound

end ADM.Quantum.TorusCone.Upper
