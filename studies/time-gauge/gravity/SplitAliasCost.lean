import SplitAliasCostBase
import SplitNyquist

/-! # An order-one response disappears at every finer cutoff for the same input -/
noncomputable section
namespace ADM.Split.AliasCost
open SplitLimit TorusSpace Filter SplitADM Repeat Real
open KernelMove (D0)
open MixTest (cost)
open Dispersion (cosMode cosProfile)
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

def k (j : ℕ) : ℤ := ((j+10:ℕ):ℤ)

def V (j : ℕ) : Cell (W.index j) → ℝ := cosMode (W.index j) (k j) 0

def profile (j : ℕ) (A : ℝ) : R := A • cosProfile (k j) 0

theorem sample_profile (n j : ℕ) (A : ℝ) :
    sample n (profile j A) = A • cosMode n (k j) 0 := by
  funext x
  exact map_smul (eval (node n x)) A (cosProfile (k j) 0)

theorem admissible (j : ℕ) {A : ℝ} (hA : |A| ≤ 1/2) :
    MixTest.Admissible (profile j A) f := by
  refine ⟨?_, ?_, f_bounds⟩
  · intro x y h
    rw [profile, map_smul, map_smul, AxialData.mode (k j) 0 x y h]
  intro x
  rw [profile, map_smul, smul_eq_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg A) (abs_cos_le_one _)).trans hA

private theorem no_divisor (n : ℕ) (r : ℤ) (hr : r ≠ 0)
    (hn : |r| < ((n+1:ℕ):ℤ)) : ¬ ((n+1:ℕ):ℤ) ∣ r := by
  intro hd
  have h : ((n+1:ℕ):ℤ) ∣ |r| := by
    rcases abs_choice r with h | h
    · rw [h]
      exact hd
    rw [h]
    exact dvd_neg.mpr hd
  exact hn.not_ge (Int.le_of_dvd (abs_pos.mpr hr) h)

/-- A fixed frequency has identically zero response when the second harmonic
and the lapse sidebands lie strictly below the number of grid sites per axis. -/
theorem resolved (n : ℕ) (m : ℤ) (A : ℝ) (hm : 2*|m|+1 < ((n+1:ℕ):ℤ)) :
    cost (-D0 n) (A • cosMode n m 0) f = 0 := by
  have hlo := neg_le_abs m
  have hup := le_abs_self m
  have hp := no_divisor n (2*m+1) (by omega) (by rw [abs_lt]; omega)
  have hn := no_divisor n (2*m-1) (by omega) (by rw [abs_lt]; omega)
  rw [mode_cost, if_neg hp, if_neg hn, sub_self, mul_zero]

theorem phase (j : ℕ) :
    (k j : ℝ) * mesh (W.index j) = π - mesh (W.index j) / 2 := by
  have hk : (k j : ℝ) = Dispersion.edge j 0 := by simp [k, Dispersion.edge]
  rw [hk, Dispersion.edge_phase]
  push_cast
  ring_nf

theorem formula (j : ℕ) (A : ℝ) :
    cost (-D0 (W.index j)) (A • V j) f =
      A^2 * sin (mesh (W.index j) / 2) * (1 + cos (mesh (W.index j) / 2)) /
        mesh (W.index j) := by
  have hp : ((W.index j+1:ℕ):ℤ) ∣ 2*k j+1 := by
    rw [show 2*k j+1 = ((W.index j+1:ℕ):ℤ) by unfold k W.index; omega]
  have hn := no_divisor (W.index j) (2*k j-1) (by omega) (by
    rw [abs_lt]
    unfold k W.index
    omega)
  rw [V, mode_cost, if_pos hp, if_neg hn, sub_zero, mul_one, phase, sin_pi_sub, cos_pi_sub,
    sub_neg_eq_add]

theorem exact_cost (j : ℕ) (A : ℝ) :
    cost (-D0 (W.index j)) (A • V j) f =
      A^2 * 2 * sin (mesh (W.index j) / 2) * sin ((k j:ℝ) * mesh (W.index j) / 2)^2 /
        mesh (W.index j) := by
  let r := (k j:ℝ) * mesh (W.index j)
  have he : 1 + cos (mesh (W.index j) / 2) = 2 * sin (r / 2)^2 := by
    have h := cos_two_mul' (r/2)
    rw [show 2 * (r/2) = r by ring, show r = π - mesh (W.index j) / 2 from phase j,
      cos_pi_sub] at h
    have hr := sin_sq_add_cos_sq (r/2)
    rw [show r = π - mesh (W.index j) / 2 from phase j] at hr ⊢
    linarith only [h,hr]
  rw [formula, he]
  unfold r
  ring_nf

theorem positive (j : ℕ) {A : ℝ} (hA : A ≠ 0) :
    0 < cost (-D0 (W.index j)) (A • V j) f := by
  have h₀ := mesh_pos (W.index j)
  have hp : mesh (W.index j) / 2 < π := by
    have hN : (1:ℝ) < ((W.index j+1:ℕ):ℝ) := by
      exact_mod_cast (show 1 < W.index j + 1 by have := W.index_ge j; omega)
    rw [mesh, div_lt_iff₀ (by norm_num : (0:ℝ) < 2),
      div_lt_iff₀ (by positivity : 0 < ((W.index j+1:ℕ):ℝ))]
    nlinarith [Real.pi_pos]
  have hs := sin_pos_of_pos_of_lt_pi (by positivity) hp
  have hc : 0 < 1 + cos (mesh (W.index j) / 2) := by
    nlinarith [sin_sq_add_cos_sq (mesh (W.index j) / 2), sq_pos_of_pos hs]
  rw [formula]
  exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hA) hs) hc) h₀

theorem limit (A : ℝ) :
    Tendsto (fun j => cost (-D0 (W.index j)) (A • V j) f) atTop (𝓝 (A^2)) := by
  have hm := Dispersion.mesh_punctured.comp W.index_top
  have hs := (Dispersion.centered_limit (1/2)).comp hm
  have hc := (Dispersion.cosine_limit (1/2)).comp hm
  have h := (hs.mul ((tendsto_const_nhds (x := (1:ℝ))).add hc)).const_mul (A^2)
  norm_num [Function.comp_def] at h
  apply h.congr
  intro j
  rw [formula]
  ring_nf

theorem finer {n j : ℕ} (h : W.index j < n) (A : ℝ) :
    cost (-D0 n) (sample n (profile j A)) f = 0 := by
  rw [sample_profile]
  apply resolved
  unfold k
  rw [abs_of_nonneg (by positivity)]
  unfold W.index at h
  omega

/-- Only the sampling grid changes between the two evaluations. -/
theorem same_input {n j : ℕ} (h : W.index j < n) {A : ℝ} (hA : A ≠ 0) :
    0 < cost (-D0 (W.index j)) (sample (W.index j) (profile j A)) f ∧
    cost (-D0 n) (sample n (profile j A)) f = 0 := by
  rw [sample_profile]
  exact ⟨positive j hA, finer h A⟩

theorem profile_limit (A : ℝ) :
    Tendsto (fun j => cost (-D0 (W.index j)) (sample (W.index j) (profile j A)) f)
      atTop (𝓝 (A^2)) := by
  simp only [sample_profile]
  exact limit A

/-- Every positive threshold below the limiting response is eventually
exceeded on the chosen grid and missed on every finer grid. -/
theorem contrast (A : ℝ) {c : ℝ} (hc : c < A^2) :
    ∀ᶠ j in atTop,
      c < cost (-D0 (W.index j)) (sample (W.index j) (profile j A)) f ∧
      ∀ n : ℕ, W.index j < n → cost (-D0 n) (sample n (profile j A)) f = 0 := by
  filter_upwards [(profile_limit A).eventually (lt_mem_nhds hc)] with j hj
  exact ⟨hj, fun _ hn => finer hn A⟩

#print axioms k
#print axioms V
#print axioms profile
#print axioms sample_profile
#print axioms admissible
#print axioms resolved
#print axioms phase
#print axioms formula
#print axioms exact_cost
#print axioms positive
#print axioms limit
#print axioms finer
#print axioms same_input
#print axioms profile_limit
#print axioms contrast
end ADM.Split.AliasCost
