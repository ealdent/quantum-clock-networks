import TorusMotionGaugeChange

/-! # Finite changes of the homogeneous kinetic form

Both endpoints use the same function f. Only its gradient couples to
a divergence. All other changes are measured on the reduced tensors. -/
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


variable {z' : Q} {n : ℝ}

private def form (S T A B : Tensor R) :=
  (1/2:ℝ) * avg (pair T A * pair S B) - avg (pair A (gaugeCross S T B))

private theorem form_self (S A B : Tensor R) :
    form S S A B = avg (kin S A B) := by
  unfold form
  rw [gaugeCross_self,gaugeAdj,pair_sub,pair_mul,pair_comm B S,pair_comm A S,kin,half,
    ← Algebra.smul_def,map_sub,map_sub,map_smul,smul_eq_mul,mul_comm (pair S B) (pair S A)]
  ring

private theorem form_diff (S T A B : Tensor R) :
    avg (kin S A B) - avg (kin T A B) = form (S-T) S A B + form T (S-T) A B := by
  rw [← form_self,← form_self]
  unfold form
  rw [gaugeCross_sub_left,gaugeCross_sub_right,sub_pair,sub_pair,pair_sub,pair_sub,
    mul_sub,sub_mul,map_sub,map_sub,map_sub,map_sub]
  ring

private theorem form_bound {S T : Tensor R} {m : ℝ}
    (hs : ∀ x, Cap x S m) (ht : ∀ x, Cap x T n) (A B : Tensor R) :
    |form S T A B| ≤ 405/2 * m * n * M A * M B := by
  have hn := (abs_nonneg _).trans (ht 0 0 0)
  have he := (M_cs A (gaugeCross S T B)).trans
    (mul_le_mul_of_nonneg_left (gaugeCross_bound hs ht B) (M_nonneg A))
  have h₁ := (L_cs (pair T A) (pair S B)).trans
    (mul_le_mul (gauge_pair_cap ht A) (gauge_pair_cap hs B) (L_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) hn) (M_nonneg A)))
  unfold form
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [he,h₁]

theorem gauge_kin_bound {q : Tensor R} (hq : ∀ x, Cap x q 2) (A B : Tensor R) :
    |avg (kin q A B)| ≤ 810 * M A * M B := by
  rw [← form_self]
  exact (form_bound hq hq A B).trans_eq (by ring)

theorem gauge_kin_matrix {q q' : Tensor R} (hq : ∀ x, Cap x q 2)
    (hq' : ∀ x, Cap x q' 2) (hd : ∀ x, Cap x (q'-q) n) (A B : Tensor R) :
    |avg (kin q' A B) - avg (kin q A B)| ≤ 810 * n * M A * M B := by
  rw [form_diff]
  exact (abs_add_le _ _).trans
    ((add_le_add (form_bound hd hq' A B) (form_bound hq hd A B)).trans_eq (by ring))

private theorem kin_diff (q A B : Tensor R) :
    avg (kin q B B) - avg (kin q A A) = avg (kin q (B-A) B) + avg (kin q A (B-A)) := by
  rw [← map_sub,← map_add]
  have hl : kin q (B-A) B = kin q B B - kin q A B :=
    eq_sub_of_add_eq (by rw [← kin_add_left,sub_add_cancel])
  have hr : kin q A (B-A) = kin q A B - kin q A A :=
    eq_sub_of_add_eq (by rw [← kin_add_right,sub_add_cancel])
  rw [hl,hr,sub_add_sub_cancel]

theorem gauge_kin_increment {q q' : Tensor R} (hq : ∀ x, Cap x q 2)
    (hq' : ∀ x, Cap x q' 2) (hd : ∀ x, Cap x (q'-q) n) (U U' : Tensor R) :
    |avg (kin q' U' U') - avg (kin q U U)| ≤
      810 * (n * M U^2 + M (U'-U) * (M U' + M U)) := by
  refine (abs_sub_le _ (avg (kin q' U U)) _).trans ?_
  rw [kin_diff]
  have h₁ := (abs_add_le _ _).trans
    (add_le_add (gauge_kin_bound hq' (U'-U) U') (gauge_kin_bound hq' U (U'-U)))
  exact (add_le_add h₁ (gauge_kin_matrix hq hq' hd U U)).trans_eq (by ring)

/-- Low-parameter increment with a correction frozen at the first endpoint. -/
theorem gauge_kin_change (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (hq' : ∀ i j k, chart.d k ((g z').q i j) = 0)
    (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (hb' : ∀ x, Cap x ((g z').q - delta) (1/256000))
    (hd : ∀ x, Cap x ((g z').q - (g z).q) n) (B B' : Tensor R) (f : R) :
    let U := reduce (g z).b B f
    let U' := reduce (g z').b B' f
    |avg (kin (g z').q B' B') - avg (kin (g z).q B B)| ≤
      810 * (n * M U^2 + M (U'-U) * (M U' + M U)) +
        W (divT chart (B'-B)) * W (grad chart f) := by
  intro U U'
  have hh := gauge_kin_increment (gauge_entry (m:=1/256000) (by norm_num) hb)
    (gauge_entry (m:=1/256000) (by norm_num) hb') hd U U'
  have he : avg (dot (divT chart B') (grad chart f)) - avg (dot (divT chart B) (grad chart f)) =
      avg (dot (divT chart (B'-B)) (grad chart f)) := by
    simp only [dot,divT,Pi.sub_apply,map_sub,Finset.sum_sub_distrib,sub_mul]
  rw [gauge_kin hq' B' f,gauge_kin hq B f,add_sub_add_comm,he]
  exact (abs_add_le _ _).trans (add_le_add hh (W_cs _ _))

theorem gauge_inverse_change (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (hb' : ∀ x, Cap x ((g z').q - delta) (1/256000))
    (hd : ∀ x, Cap x ((g z').q - (g z).q) n) (x : Point) :
    Cap x ((g z').b - (g z).b) (36*n) := by
  have ht := gauge_entry (m:=1/64000) (by norm_num) (gauge_inverse hb) x
  have hs := gauge_entry (m:=1/64000) (by norm_num) (gauge_inverse hb') x
  have h := (hs.contract (hd x)).contract ht
  rw [act_sub,sub_act,(g z').inverse,delta_act,act_assoc,(g z).reverse,act_delta] at h
  intro i j
  have he := h i j
  simp only [Pi.sub_apply,map_sub] at he ⊢
  rw [abs_sub_comm]
  exact he.trans_eq (by ring)

theorem gauge_reduce_delta (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (hb' : ∀ x, Cap x ((g z').q - delta) (1/256000))
    (hd : ∀ x, Cap x ((g z').q - (g z).q) n) (B B' : Tensor R) (f : R) :
    M (reduce (g z').b B' f - reduce (g z).b B f) ≤
      M (B'-B) + 11664 * n * M (hess f) :=
  (gauge_reduce_change hb hb' (gauge_inverse_change hb hb' hd) B B' f).trans_eq (by ring)

#print axioms gauge_inverse_change
#print axioms gauge_reduce_delta
#print axioms gauge_kin_bound
#print axioms gauge_kin_matrix
#print axioms gauge_kin_increment
#print axioms gauge_kin_change
end ADM.Quantum.Motion
