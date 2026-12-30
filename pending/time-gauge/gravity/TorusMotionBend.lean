import TorusMotionBendFactor
import TorusMotionComplement
import TorusMotionGaugeTest

/-! # Small kinetic tests and first differences at fixed position wave

The coefficient of a factored scalar and its first spatial derivatives
are uniformly small. At fixed wave only the coefficient changes, so the
difference estimate needs no spatial derivative of the momentum. -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter TorusSpace
open scoped Topology
open TorusAtlas (Atlas)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 800000

variable {s c ε : ℝ}

namespace Bend
variable {F : Input → R}

theorem Factored.small (hf : Factored s F) (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), L (F d) ≤ ε * G (waveQ d) ∧
      ∀ k, L (chart.d k (F d)) ≤ ε * G (waveQ d) := by
  obtain ⟨C,hC,hz,heq⟩ := hf
  have ht : 0 < ε / 18 := by positivity
  have hd : ∀ i j k, chart.d k (C (center s) i j) = 0 := by simp [hz]
  filter_upwards [heq,tensor_small hC hz ht,tensor_grad_small hC hd ht] with d h h₁ h₂
  rw [h]
  have hm := (gauge_pair_cap h₁ (waveQ d)).trans
    (mul_le_mul_of_nonneg_left (M_waveQ_le_G d) (by positivity))
  constructor
  · exact hm.trans (mul_le_mul_of_nonneg_right (by linarith) (G_nonneg _))
  intro k
  have hk : ∀ x, Cap x (dT chart k (C d)) (ε/18) := fun x i j => h₂ x i j k
  have ha := (gauge_pair_cap hk (waveQ d)).trans
    (mul_le_mul_of_nonneg_left (M_waveQ_le_G d) (by positivity))
  have hb := (gauge_pair_cap h₁ (dT chart k (waveQ d))).trans
    (mul_le_mul_of_nonneg_left (M_d (waveQ d) k) (by positivity))
  rw [dT_pair]
  exact (L_add _ _).trans ((add_le_add ha hb).trans_eq (by ring))

theorem Factored.diff (hf : Factored s F) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (center s,center s), waveQ p.1 = waveQ p.2 →
      L (F p.1 - F p.2) ≤ K * ‖p.1 - p.2‖ * G (waveQ p.2) := by
  obtain ⟨C,hC,_,heq⟩ := hf
  obtain ⟨K,hK,hL⟩ := tensor_lip hC
  refine ⟨9*K,by positivity,?_⟩
  filter_upwards [heq.prod_nhds heq,hL] with p hp hl hw
  rw [hp.1,hp.2,hw,← sub_pair,mul_assoc 9]
  exact (gauge_pair_cap hl _).trans
    (mul_le_mul_of_nonneg_left (M_waveQ_le_G p.2) (by positivity))

private theorem gradient_entries {A : Tensor R} {m : ℝ} (h : ∀ k, M (dT chart k A) ≤ m) :
    G A ≤ 3 * m := by
  have hm := (M_nonneg _).trans (h 0)
  apply le_of_sq_le_sq _ (by positivity)
  rw [G_sq_sum]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (M_nonneg _) (h i) 2).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,I,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [sq_nonneg m]

theorem tensor_H1 {A : Input → Tensor R} (h : ∀ i j, Factored s (fun d => A d i j))
    (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), H1 (A d) ≤ ε * G (waveQ d) := by
  have hb i j := (h i j).small (by positivity : 0 < ε / 36)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hb i)] with d hd
  have hm := gauge_M_entries (A:=A d) fun i j => (hd i j).1
  have hg := gradient_entries (A:=A d) fun k =>
    gauge_M_entries (A:=dT chart k (A d)) fun i j => (hd i j).2 k
  exact (add_le_add hm hg).trans_eq (by ring)

theorem tensor_diff {A : Input → Tensor R} (h : ∀ i j, Factored s (fun d => A d i j)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (center s,center s), waveQ p.1 = waveQ p.2 →
      M (A p.1 - A p.2) ≤ K * ‖p.1 - p.2‖ * G (waveQ p.2) := by
  choose C hC hL using fun i j => (h i j).diff
  let D := ∑ i, ∑ j, C i j
  have ht : 0 < D := Finset.sum_pos (fun i _ =>
    Finset.sum_pos (fun j _ => hC i j) Finset.univ_nonempty) Finset.univ_nonempty
  have hb (i j : I) : C i j ≤ D :=
    (Finset.single_le_sum (f:=C i) (fun k _ => (hC i k).le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun k => ∑ l, C k l)
        (fun k _ => Finset.sum_nonneg fun l _ => (hC k l).le) (Finset.mem_univ i))
  refine ⟨9*D,by positivity,?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hL i)] with p hp hw
  rw [mul_assoc 9,mul_assoc 9]
  refine gauge_M_entries fun i j => (hp i j hw).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb i j) (norm_nonneg _))
    (G_nonneg _)

#print axioms Factored.small
#print axioms Factored.diff
#print axioms tensor_H1
#print axioms tensor_diff
end Bend

theorem test_small (u : Atlas s c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), H1 (waveTest u d) ≤ ε * G (waveQ d) :=
  Bend.tensor_H1 (A:=waveTest u) (Bend.test_factored u) he

theorem test_diff (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (center s,center s), waveQ p.1 = waveQ p.2 →
      M (waveTest u p.1 - waveTest u p.2) ≤ K * ‖p.1 - p.2‖ * G (waveQ p.2) :=
  Bend.tensor_diff (A:=waveTest u) (Bend.test_factored u)

theorem diffK_small (u : Atlas s c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), L (lowDiff u d) ≤ ε * G (waveQ d) :=
  ((Bend.lowDiff_factored u).small he).mono fun _ h => h.1

theorem diffK_diff (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (center s,center s), waveQ p.1 = waveQ p.2 →
      L (lowDiff u p.1 - lowDiff u p.2) ≤ K * ‖p.1 - p.2‖ * G (waveQ p.2) :=
  (Bend.lowDiff_factored u).diff

#print axioms test_small
#print axioms test_diff
#print axioms diffK_small
#print axioms diffK_diff
end ADM.Quantum.Motion
