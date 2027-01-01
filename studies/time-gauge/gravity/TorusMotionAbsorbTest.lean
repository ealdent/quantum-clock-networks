import TorusMotionAbsorbBase

/-! # Frozen scalar constraint tested against the mean and the corrector -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace Wheeler
open TorusAtlas (Atlas Ball)
open TorusStaticKin (reduce lap reduce_trace)
open TorusLapse (Cap)
open Real (exp sqrt)
open LatticeLift (kin)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

variable {s c A ε η K : ℝ} {u : Atlas s c} {d : TorusAtlas.State}

private theorem derivative_size {T : Tensor R} {m : ℝ}
    (h : ∀ i, M (dT chart i T) ≤ m) : G T ≤ 3 * m := by
  have hm := (M_nonneg _).trans (h 0)
  apply le_of_sq_le_sq _ (by positivity)
  rw [G_sq_sum]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (M_nonneg _) (h i) 2)
  refine ht.trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,I,nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith only [sq_nonneg m]

theorem cap_times_field {T : Tensor R} (hc : ∀ x, Cap x T ε) (f : R) :
    M (f • T) ≤ 9 * (ε * L f) := by
  apply gauge_M_entries
  intro i j
  change L (f * T i j) ≤ _
  rw [mul_comm]
  exact L_mul (f := T i j) (fun x => hc x i j) f

theorem cap_H1 {T : Tensor R} (hc : ∀ x, Cap x T ε)
    (hd : ∀ x i, Cap x (dT chart i T) ε) : H1 T ≤ 36 * ε := by
  have h (A : Tensor R) (hA : ∀ x, Cap x A ε) : M A ≤ 9 * ε := by
    simpa only [one_smul,L_one,mul_one] using cap_times_field hA 1
  unfold H1
  have hg := derivative_size (T:=T) (fun i => h _ (fun x => hd x i))
  linarith only [h T hc,hg]

theorem cap_H1_mean_free {T : Tensor R} (hc : ∀ x, Cap x T ε)
    (hd : ∀ x i, Cap x (dT chart i T) ε) {f : R} (hf : avg f = 0) :
    H1 (f • T) ≤ 63 * ε * W (grad chart f) := by
  have hε := (abs_nonneg _).trans (hc 0 0 0)
  have hb := mul_le_mul_of_nonneg_left (gauge_poincare hf) hε
  have hh (i : I) : M (dT chart i (f • T)) ≤ 18 * ε * W (grad chart f) := by
    rw [dT_scale]
    refine (M_add _ _).trans ?_
    linarith only [cap_times_field (T:=dT chart i T) (fun x => hd x i) f,
      cap_times_field hc (chart.d i f),hb,mul_le_mul_of_nonneg_left (L_d f i) hε]
  unfold H1
  linarith only [cap_times_field hc f,hb,derivative_size hh]

theorem trace_split (h : AbsorbData u d A ε) :
    pair (g (u.core (low d))).q (waveP u d) =
      scalarSource u d + pair ((g (u.core (low d))).q - scalarTest u d) (waveP u d) := by
  rw [sub_pair,pair_comm (scalarTest u d),scalar_wave h.ball]
  abel

theorem trace_mean (h : AbsorbData u d A ε) (f : R) :
    |avg (pair (g (u.core (low d))).q (waveP u d))| ≤
      ε * G (waveQ d) + 11664 * ε *
        (M (reduce (g (u.core (low d))).b (waveP u d) f) + W (grad chart f)) := by
  rw [trace_split h,map_add]
  refine (abs_add_le _ _).trans (add_le_add h.mean ?_)
  refine (gauge_weak (low_q_const h.ball) h.background _ _ f).trans ?_
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (M_nonneg _) (W_nonneg _))
  linarith only [cap_H1 h.coeff h.deriv]

theorem trace_test (h : AbsorbData u d A ε) {f : R} (hf : avg f = 0) :
    |avg (f * pair (g (u.core (low d))).q (waveP u d))| ≤
      A * G (waveQ d) * W (grad chart f) + 20412 * ε * W (grad chart f) *
        (M (reduce (g (u.core (low d))).b (waveP u d) f) + W (grad chart f)) := by
  rw [trace_split h,mul_add,← scale_pair,map_add]
  refine (abs_add_le _ _).trans (add_le_add (h.source f hf) ?_)
  refine (gauge_weak (low_q_const h.ball) h.background _ _ f).trans ?_
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (M_nonneg _) (W_nonneg _))
  linarith only [cap_H1_mean_free h.coeff h.deriv hf]

#print axioms trace_mean
#print axioms trace_test
end ADM.Quantum.Motion
