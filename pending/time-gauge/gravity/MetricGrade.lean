import MetricGradeKinetic

/-! # Finite metric grades of the reduced gravitational packet

A label of metric Euler weight r shifts the integral grade by −4r.
Each nonzero omitted-index phase term in the recursion thus contributes
twice its actual power in the reduced expansion. -/
noncomputable section
namespace ADM.Quantum.Response.Order.TensorSeries
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000

variable {n : ℤ} {p : Wave}

theorem geo_M {a : Integrated} {r : ℝ} (ha : scaleAt a = r • a)
    (j : ℤ) (hj : (j:ℝ) = -4*r) (h : Eigen geo (-1/3) n p) :
    Eigen geo (-1/3) (n+j) (M a p) := by
  intro t
  apply Subtype.ext
  funext z
  have e : (Real.exp (r*(4/3*t)):ℂ) = character (-1/3) j t := by
    rw [character,ex,hj]
    ring_nf
  rw [geo_eval,M_apply,finite_weight (4/3*t) z ha,geo_at h,
    Complex.ofReal_mul,e,w_smul,M_apply,char_add]
  ring

theorem geo_volume (h : Eigen geo (-1/3) n p) :
    Eigen geo (-1/3) (n-6) (mult metric.v p) := by
  rw [sub_eq_add_neg,← M_label]
  exact geo_M volume_weight (-6) (by norm_num) h

theorem geo_correction (c : ℝ) (i : ℕ) (h : Eigen geo (-1/3) n p) :
    Eigen geo (-1/3) (n+(4*(i:ℤ)-2)) (M (correction c i) p) := by
  apply geo_M (system.phase_weight c i) _ _ h
  unfold Gradient.wt
  push_cast
  ring

theorem geo_first (c : ℝ) (h : Eigen geo (-1/3) n p) :
    Eigen geo (-1/3) (n-2) (M (correction c 0) p) := by
  simpa only [Nat.cast_zero,mul_zero,zero_sub,sub_eq_add_neg] using geo_correction c 0 h

theorem geo_tail (c : ℝ) (i : ℕ) (h : Eigen geo (-1/3) n p) :
    Eigen geo (-1/3) (n+2*((i:ℤ)+1)) (M (tail c i) p) := by
  unfold tail
  split
  · have e : n+(4*(((i/2+1:ℕ):ℤ))-2) = n+2*((i:ℤ)+1) := by omega
    rw [← e]
    exact geo_correction c (i/2+1) h
  · intro t
    rw [map_zero,LinearMap.zero_apply,map_zero,smul_zero]

theorem packet_degree (c : ℝ) (n : ℕ) :
    Eigen geo (-1/3) (2*(n:ℤ)) (packet c n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [packet_zero,Nat.cast_zero,mul_zero]
      exact geo_seed
    | succ n =>
      let W := stabilizer geo (-1/3) (2*((n+1:ℕ):ℤ))
      have e : ((n:ℂ)+1) • packet c (n+1) ∈ W := by
        rw [packet_step]
        refine W.sum_mem fun i hi => W.smul_mem _ ?_
        have hj := Finset.mem_antidiagonal.mp hi
        have u := geo_tail c i.1 (ih i.2 (by omega))
        rw [show 2*(i.2:ℤ)+2*((i.1:ℤ)+1) = 2*((n+1:ℕ):ℤ) by omega] at u
        exact u
      have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have u := W.smul_mem (((n:ℂ)+1)⁻¹) e
      rw [inv_smul_smul₀ hn] at u
      exact u

theorem packet_scale (c : ℝ) (n : ℕ) (z : Q) (t : ℝ) :
    (packet c n).val (rescale (4/3*t) z) = (ex (-2/3*t))^n * (packet c n).val z := by
  rw [geo_at (packet_degree c n),character,ex,ex,← Complex.ofReal_pow,← Real.exp_nat_mul]
  push_cast
  ring_nf

#print axioms geo_M
#print axioms geo_volume
#print axioms geo_correction
#print axioms geo_first
#print axioms geo_tail
#print axioms packet_degree
#print axioms packet_scale
end ADM.Quantum.Response.Order.TensorSeries
