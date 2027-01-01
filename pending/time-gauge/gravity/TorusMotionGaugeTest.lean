import TorusMotionGaugeKinetic

/-! # Weak control of the uncorrected momentum

Move one derivative from the correction to an arbitrary smooth tensor test.
The polarized constant matrix estimate also controls the cost of using the
same scalar test when the metric changes. -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open TorusSpace Wheeler
open LatticeLift (kin kin_scale_left kin_scale_right kin_add_left kin_add_right
  div_add div_scale pair_rate rate_pair)
open TorusStaticKin (lap hess correction reduce inverse_constant correction_div correction_null
  correction_sym correction_trace correction_pair kin_swap reduce_trace)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {z : Q} {B A : Tensor R} {f : R}


theorem gauge_W_entries {v : Vec R} {m : ℝ} (h : ∀ i, L (v i) ≤ m) :
    W v ≤ 3 * m := by
  have hm := (L_nonneg _).trans (h 0)
  apply le_of_sq_le_sq _ (by positivity)
  rw [W_sq_sum]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (L_nonneg _) (h i) 2)
  refine ht.trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,I,nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith only [sq_nonneg m]

theorem gauge_M_entries {A : Tensor R} {m : ℝ} (h : ∀ i j, L (A i j) ≤ m) :
    M A ≤ 9 * m := by
  have ht (i : I) := gauge_W_entries (v:=A i) (h i)
  have hm := (L_nonneg _).trans (h 0 0)
  apply le_of_sq_le_sq _ (by positivity)
  rw [M_sq_sum]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (W_nonneg _) (ht i) 2)
  refine hs.trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,I,nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith only [sq_nonneg m]

/-- Bilinear polarization in the inverse metric. -/
def gaugeCross (S T A : Tensor R) : Tensor R := fun i j =>
  (pair A S * T i j) - ∑ k, S i k * ∑ l, T j l * A k l

theorem gaugeCross_self (J F : Tensor R) : gaugeCross J J F = gaugeAdj J F := rfl

theorem gaugeCross_entry {S T : Tensor R} {m n : ℝ}
    (hs : ∀ x, Cap x S m) (ht : ∀ x, Cap x T n) (A : Tensor R) (i j : I) :
    L (gaugeCross S T A i j) ≤ 18*m*n*M A := by
  have hm := (abs_nonneg _).trans (hs 0 0 0)
  have hn := (abs_nonneg _).trans (ht 0 0 0)
  unfold gaugeCross
  refine (gauge_L_sub _ _).trans ?_
  rw [pair_comm A S,mul_comm (pair S A)]
  have h₁ := (L_mul (f:=T i j) (fun x => ht x i j) _).trans
    (mul_le_mul_of_nonneg_left (gauge_pair_cap hs A) hn)
  have h₂ : L (∑ k, S i k * ∑ l, T j l * A k l) ≤ 3*(m*(3*(n*M A))) := by
    refine gauge_L_sum fun k => (L_mul (f:=S i k) (fun x => hs x i k) _).trans
      (mul_le_mul_of_nonneg_left ?_ hm)
    refine gauge_L_sum fun l => (L_mul (f:=T j l) (fun x => ht x j l) _).trans
      (mul_le_mul_of_nonneg_left (L_tensor A k l) hn)
  linarith only [h₁,h₂]

theorem gaugeCross_bound {S T : Tensor R} {m n : ℝ}
    (hs : ∀ x, Cap x S m) (ht : ∀ x, Cap x T n) (A : Tensor R) :
    M (gaugeCross S T A) ≤ 162*m*n*M A :=
  (gauge_M_entries (gaugeCross_entry hs ht A)).trans_eq (by ring)

theorem gaugeAdj_d {J : Tensor R} (hj : ∀ i j k, chart.d k (J i j) = 0)
    (F : Tensor R) (k : I) : dT chart k (gaugeAdj J F) = gaugeAdj J (dT chart k F) := by
  funext i j
  simp only [dT,gaugeAdj,pair,both,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_sum,
    Derivation.leibniz,hj,mul_zero,add_zero,zero_add]
  simp only [mul_comm]

theorem gaugeAdj_div (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (hb : ∀ x, Cap x ((g z).q - delta) (1/256000)) (F : Tensor R) :
    W (divT chart (gaugeAdj (g z).b F)) ≤ 648 * G F := by
  have hi := inverse_constant z hq
  have hJ : ∀ x, Cap x (g z).b 2 :=
    gauge_entry (m:=1/64000) (by norm_num) (gauge_inverse hb)
  rw [show 648 * G F = 3*(3*(72*G F)) by ring]
  refine gauge_W_entries fun i => gauge_L_sum fun k => ?_
  change L (dT chart k (gaugeAdj (g z).b F) k i) ≤ _
  rw [gaugeAdj_d hi,← gaugeCross_self]
  linarith only [gaugeCross_entry hJ hJ (dT chart k F) k i,M_d F k]

theorem gauge_weak (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (hb : ∀ x, Cap x ((g z).q - delta) (1/256000)) (B F : Tensor R) (f : R) :
    |avg (pair F B)| ≤ 324 * H1 F * (M (reduce (g z).b B f) + W (grad chart f)) := by
  let U := reduce (g z).b B f
  have h₁ : |avg (pair F (gaugePart z f))| ≤ 324 * G F * W (grad chart f) := by
    rw [gauge_test_eq,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have h := (W_cs (divT chart (gaugeAdj (g z).b F)) (grad chart f)).trans
      (mul_le_mul_of_nonneg_right (gaugeAdj_div hq hb F) (W_nonneg _))
    linarith only [h]
  calc
    _ = |avg (pair F U) + avg (pair F (gaugePart z f))| := by
      rw [← map_add,← pair_add,gauge_split]
    _ ≤ M F * M U + 324 * G F * W (grad chart f) :=
      (abs_add_le _ _).trans (add_le_add (M_cs F U) h₁)
    _ ≤ _ := by
      change _ ≤ 324 * (M F + G F) * (M U + W (grad chart f))
      linarith only [mul_nonneg (M_nonneg F) (M_nonneg U),
        mul_nonneg (M_nonneg F) (W_nonneg (grad chart f)),mul_nonneg (G_nonneg F) (M_nonneg U)]

#print axioms gaugeCross_bound
#print axioms gaugeAdj_div
#print axioms gauge_weak
end ADM.Quantum.Motion
