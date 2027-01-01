import TorusMovingGauge

/-! # Changing the metric, weight and momentum with one frozen potential

All weight derivatives lie inside the two divergences. The change of the
reduced momentum is measured in L². No derivative of the corrector along
the step is used. -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology
open TorusSpace Wheeler
open LatticeLift (kin kin_add_left kin_add_right kin_scale_right)
open TorusStaticKin (lap hess correction reduce correction_pair kin_swap reduce_trace lap_add)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000

variable {z : Q} {B A : Tensor R} {f w : R} {η ε : ℝ}

variable {z' : Q} {w' : R} {n : ℝ}

theorem kin_weight (q A B : Tensor R) (w : R) :
    w * kin q A B = kin q (w • A) B := by
  rw [kin,kin,scale_pair,pair_mul]
  ring

theorem weighted_bound {q : Tensor R} {r : ℝ} (hq : ∀ x, Cap x q 2)
    (hw : ∀ x, |eval x w| ≤ r) (A B : Tensor R) :
    |avg (w * kin q A B)| ≤ 810 * r * M A * M B := by
  rw [kin_weight]
  exact (gauge_kin_bound hq _ B).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (M_mul hw A) (by norm_num : (0:ℝ) ≤ 810)) (M_nonneg _)).trans_eq (by ring))

private theorem weighted_field {q q' : Tensor R} (hq : ∀ x, Cap x q 2)
    (hq' : ∀ x, Cap x q' 2) (hd : ∀ x, Cap x (q'-q) n)
    (hw' : ∀ x, |eval x w'| ≤ 2) (hw : ∀ x, |eval x (w'-w)| ≤ n) (A : Tensor R) :
    |avg (w' * kin q' A A) - avg (w * kin q A A)| ≤ 2430*n*M A^2 := by
  refine (abs_sub_le _ (avg (w' * kin q A A)) _).trans ?_
  have ht : |avg (w' * kin q' A A) - avg (w' * kin q A A)| ≤
      810*n*(2*M A)*M A := by
    rw [kin_weight,kin_weight]
    exact (gauge_kin_matrix hq hq' hd _ A).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (M_mul hw' A)
        (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hw 0)))) (M_nonneg A))
  have hv := weighted_bound hq hw A A
  rw [sub_mul,map_sub] at hv
  exact (add_le_add ht hv).trans_eq (by ring)

theorem weighted_increment {q q' : Tensor R} (hq : ∀ x, Cap x q 2)
    (hq' : ∀ x, Cap x q' 2) (hd : ∀ x, Cap x (q'-q) n)
    (hw' : ∀ x, |eval x w'| ≤ 2) (hw : ∀ x, |eval x (w'-w)| ≤ n) (U U' : Tensor R) :
    |avg (w' * kin q' U' U') - avg (w * kin q U U)| ≤
      2430*n*M U^2 + 1620*M (U'-U)*(M U' + M U) := by
  refine (abs_sub_le _ (avg (w' * kin q' U U)) _).trans ?_
  have hk : kin q' U' U' - kin q' U U = kin q' (U'-U) U' + kin q' U (U'-U) := by
    have hl : kin q' (U'-U) U' = kin q' U' U' - kin q' U U' :=
      eq_sub_of_add_eq (by rw [← kin_add_left,sub_add_cancel])
    have hr : kin q' U (U'-U) = kin q' U U' - kin q' U U :=
      eq_sub_of_add_eq (by rw [← kin_add_right,sub_add_cancel])
    rw [hl,hr,sub_add_sub_cancel]
  have t := (abs_add_le _ _).trans
    (add_le_add (weighted_bound hq' hw' (U'-U) U') (weighted_bound hq' hw' U (U'-U)))
  rw [← map_add,← mul_add,← hk,mul_sub,map_sub] at t
  exact (add_le_add t (weighted_field hq hq' hd hw' hw U)).trans_eq (by ring)

def fluxDiff (w w' : R) (A A' : Tensor R) : Vec R :=
  divT chart (w' • A') - divT chart (w • A)

theorem weighted_secant
    (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (hb' : ∀ x, Cap x ((g z').q - delta) (1/256000))
    (hd : ∀ x, Cap x ((g z').q - (g z).q) n)
    (hw' : ∀ x, |eval x w'| ≤ 2) (hw : ∀ x, |eval x (w'-w)| ≤ n)
    (B B' : Tensor R) (f : R) :
    let U := reduce (g z).b B f
    let d := M (B'-B) + 11664*n*M (hess f)
    |avg (w' * kin (g z').q B' B') - avg (w * kin (g z).q B B)| ≤
      2430*n*M U^2 + 1620*d*(2*M U + d) +
      (W (fluxDiff w w' B B') +
       (1/2:ℝ)*W (fluxDiff w w' (gaugePart z f) (gaugePart z' f))) * W (grad chart f) := by
  intro U d
  let U' := reduce (g z').b B' f
  have hΔ : M (U'-U) ≤ d := gauge_reduce_delta hb hb' hd B B' f
  have h₁ : M U' + M U ≤ 2 * M U + d := by
    have h := M_add (U'-U) U
    rw [sub_add_cancel] at h
    linarith only [h,hΔ]
  have ht := weighted_increment (gauge_entry (m:=1/256000) (by norm_num) hb)
    (gauge_entry (m:=1/256000) (by norm_num) hb') hd hw' hw U U'
  have hs := ht.trans (add_le_add le_rfl (mul_le_mul
    (mul_le_mul_of_nonneg_left hΔ (by norm_num : (0:ℝ) ≤ 1620))
    h₁ (add_nonneg (M_nonneg _) (M_nonneg _))
    (mul_nonneg (by norm_num) ((M_nonneg _).trans hΔ))))
  have he (T T' : Vec R) :
      |avg (dot T' (grad chart f)) - avg (dot T (grad chart f))| ≤
        W (T'-T) * W (grad chart f) := by
    rw [← map_sub,dot_comm T',dot_comm T,← dot_sub,dot_comm]
    exact W_cs _ _
  have hd₁ := he (divT chart (w • B)) (divT chart (w' • B'))
  have hd₂ := he (divT chart (w • gaugePart z f)) (divT chart (w' • gaugePart z' f))
  rw [weighted_kin z' w' B' f,weighted_kin z w B f]
  unfold fluxDiff
  unfold U U' at *
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hs).1,(abs_le.mp hd₁).1,(abs_le.mp hd₂).2]
  · linarith only [(abs_le.mp hs).2,(abs_le.mp hd₁).2,(abs_le.mp hd₂).1]

#print axioms kin_weight
#print axioms weighted_bound
#print axioms weighted_increment
#print axioms weighted_secant
end ADM.Quantum.Motion.Moving
