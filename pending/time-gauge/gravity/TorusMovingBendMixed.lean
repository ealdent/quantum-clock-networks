import TorusMovingBendCoefficients
import TorusMovingGauge

/-! # Moving two-point estimates without a zero-mean restriction on the position modes -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid)
open TorusLapse (Cap)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000

variable {s c ε : ℝ} {u : Atlas s c} {d z : Input}

namespace Factor

variable {F : Duo → R}

theorem Factored.small (hf : Factored s F) (he : 0 < ε) :
    ∀ᶠ p in 𝓝 (diagonal s),
      L (F p) ≤ ε * H1 (displacement p.1 p.2) ∧
      ∀ k, L (chart.d k (F p)) ≤ ε * H1 (displacement p.1 p.2) := by
  obtain ⟨C,hC,hz,heq⟩ := hf
  have ht : 0 < ε / 9 := by positivity
  have h₁ (i j : I) := (hC i j).small (by rw [hz]; rfl) ht
  have h₂ (i j k : I) := ((hC i j).d k).small (by simp [hz]) ht
  filter_upwards [heq,eventually_all.mpr fun i => eventually_all.mpr (h₁ i),
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr (h₂ i j)]
    with p hp ha hb
  let X := displacement p.1 p.2
  have hc : ∀ x, Cap x (C p) (ε/9) := fun x i j => ha i j x
  simp only [hp,H1]
  constructor
  · exact (gauge_pair_cap hc X).trans (by
      linarith only [mul_nonneg he.le (G_nonneg X)])
  intro k
  have hd : ∀ x, Cap x (dT chart k (C p)) (ε/9) := fun x i j => hb i j k x
  have hx := (gauge_pair_cap hc (dT chart k X)).trans
    (mul_le_mul_of_nonneg_left (M_d X k) (by positivity))
  rw [dT_pair]
  exact (L_add _ _).trans ((add_le_add (gauge_pair_cap hd X) hx).trans_eq (by ring))

private theorem tensor_lip {A : Duo → Tensor R}
    (h : ∀ i j, Joint s (fun p => A p i j)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s), ∀ x,
      Cap x (A p.1 - A p.2) (K * ‖p.1 - p.2‖) := by
  choose C hC hD using fun i j => (h i j).lip
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_pos (fun i _ =>
    Finset.sum_pos (fun j _ => hC i j) Finset.univ_nonempty) Finset.univ_nonempty, ?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hD i)] with p hp x i j
  have h₀ (i j) : 0 ≤ C i j := (hC i j).le
  refine (hp i j x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (Finset.single_le_sum (s:=Finset.univ) (f:=C i) (fun k _ => h₀ i k)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun k => ∑ l, C k l)
      (fun k _ => Finset.sum_nonneg fun l _ => h₀ k l) (Finset.mem_univ i))

theorem Factored.diff (hf : Factored s F) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
      displacement p.1.1 p.1.2 = displacement p.2.1 p.2.2 →
      L (F p.1 - F p.2) ≤ K * ‖p.1 - p.2‖ * M (displacement p.2.1 p.2.2) := by
  obtain ⟨C,hC,_,heq⟩ := hf
  obtain ⟨K,hK,hL⟩ := tensor_lip hC
  refine ⟨9*K,by positivity,?_⟩
  filter_upwards [heq.prod_nhds heq,hL] with p hp hl hw
  rw [hp.1,hp.2,hw,← sub_pair,mul_assoc 9]
  exact gauge_pair_cap hl _

private theorem gradient_entries {A : Tensor R} {m : ℝ} (h : ∀ k, M (dT chart k A) ≤ m) :
    G A ≤ 3 * m := by
  have hm := (M_nonneg _).trans (h 0)
  apply le_of_sq_le_sq _ (by positivity)
  rw [G_sq_sum]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (M_nonneg _) (h i) 2).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,I,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [sq_nonneg m]

theorem tensor_H1 {A : Duo → Tensor R} (h : ∀ i j, Factored s (fun p => A p i j))
    (he : 0 < ε) :
    ∀ᶠ p in 𝓝 (diagonal s), H1 (A p) ≤ ε * H1 (displacement p.1 p.2) := by
  have hb i j := (h i j).small (by positivity : 0 < ε / 36)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hb i)] with p hp
  have hm := gauge_M_entries (A:=A p) fun i j => (hp i j).1
  have hg := gradient_entries (A:=A p) fun k =>
    gauge_M_entries (A:=dT chart k (A p)) fun i j => (hp i j).2 k
  exact (add_le_add hm hg).trans_eq (by ring)

theorem tensor_diff {A : Duo → Tensor R} (h : ∀ i j, Factored s (fun p => A p i j)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
      displacement p.1.1 p.1.2 = displacement p.2.1 p.2.2 →
      M (A p.1 - A p.2) ≤ K * ‖p.1 - p.2‖ * M (displacement p.2.1 p.2.2) := by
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
    (M_nonneg _)

#print axioms Factored.small
#print axioms Factored.diff
#print axioms tensor_H1
#print axioms tensor_diff
end Factor

theorem mixed_small (b : Gauge u) (he : 0 < ε) :
    ∀ᶠ p in 𝓝 (diagonal s),
      H1 (mixed b p.1 p.2) ≤ ε * H1 (displacement p.1 p.2) :=
  Factor.tensor_H1 (A:=fun p => mixed b p.1 p.2) (Factor.mixed_factored b) he

theorem mixed_diff (b : Gauge u) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
      displacement p.1.1 p.1.2 = displacement p.2.1 p.2.2 →
      M (mixed b p.1.1 p.1.2 - mixed b p.2.1 p.2.2) ≤
        K * ‖p.1 - p.2‖ * M (displacement p.2.1 p.2.2) :=
  Factor.tensor_diff (A:=fun p => mixed b p.1 p.2) (Factor.mixed_factored b)

#print axioms mixed_small
#print axioms mixed_diff
end ADM.Quantum.Motion.Moving
