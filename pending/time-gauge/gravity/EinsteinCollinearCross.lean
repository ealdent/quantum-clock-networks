import EinsteinCollinearInverse

/-! # The two corrections to the connection

After contracting with the flat inverse and a linearized plane wave,
only the longitudinal projection of the second connection is needed. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset LatticeTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

namespace Collinear

def longitudinal (v : Vec ℝ) (D : Connection ℝ) : Tensor ℝ := ∑ k, v k • D k

theorem contract_linear {D : Connection ℝ} (hd : ∀ k, Sym (D k))
    {v : Vec ℝ} {C : Tensor ℝ} (hc : Sym C) (nc : Normal v C) (tc : diag C = 0) :
    contract delta D (linear v C) = pair C (longitudinal v D) / 2 := by
  rw [contract_block _ _ _ (linear_sym _ hc)
    (by intro k; rw [linear_top hc tc nc,mul_zero]),pair_delta]
  have e : diag (block D (linear v C)) =
      ∑ k, pair (D k) (transpose (slice (linear v C) k)) := by
    simp only [diag,block,pair,slice,transpose]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun l _ => ?_
    rw [linear_sym v hc l]
  rw [e,longitudinal,pair_sum,sum_div]
  apply sum_congr rfl
  intro k _
  have h : pair (D k) (outer v (C k)) = pair (D k) (outer (C k) v) := by
    rw [← outer_flip,pair_transpose,sym_transpose (hd k)]
  rw [linear_slice v hc,transpose_scale,transpose_sub,transpose_add,transpose_scale,sym_transpose hc,
    outer_flip,outer_flip,pair_mul,pair_sub,pair_add,pair_mul,pair_mul,h,pair_comm C]
  ring

theorem linear_contract {D : Connection ℝ} (hd : ∀ k, Sym (D k))
    {v : Vec ℝ} {C : Tensor ℝ} (hc : Sym C) (nc : Normal v C) (tc : diag C = 0) :
    contract delta (linear v C) D = pair C (longitudinal v D) / 2 := by
  rw [← contract_linear hd hc nc tc,contract_block _ _ _ hd
      (by intro k; rw [linear_trace v hc tc,zero_mul]),
    contract_block _ _ _ (linear_sym _ hc) (by intro k; rw [linear_top hc tc nc,mul_zero]),
    block_flip,pair_transpose,sym_transpose delta_sym]

theorem linear_long {v : Vec ℝ} {A : Tensor ℝ} (hn : Normal v A) :
    longitudinal v (linear v A) = (-dot v v / 2) • A := by
  funext i j
  simp only [longitudinal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,linear,first,symbol,dot]
  have e : ∀ k, v k * (1/2 * (v i * A k j + v j * A k i - v k * A i j)) =
      v i/2 * (v k * A k j) + v j/2 * (v k * A k i) - (v k * v k) * (A i j/2) := by
    intro k; ring
  simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,hn i,hn j]
  ring

theorem raised_long {v : Vec ℝ} {A : Tensor ℝ} (hn : Normal v A) (D : Connection ℝ) :
    longitudinal v (raised A D) = 0 := by
  funext i j
  simp only [longitudinal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,raised,mul_sum,Pi.zero_apply]
  rw [sum_comm]
  apply sum_eq_zero
  intro l _
  simp only [← mul_assoc,← sum_mul,hn l,zero_mul]

def jordan (A B : Tensor ℝ) : Tensor ℝ := (1/2:ℝ) • (act B A + act A B)

theorem normal_act {v : Vec ℝ} {A : Tensor ℝ} (ha : Normal v A) (B : Tensor ℝ) :
    Normal v (act A B) := by
  intro j
  simp only [act,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  simp only [← mul_assoc,← sum_mul,ha k,zero_mul]

theorem jordan_sym {A B : Tensor ℝ} (ha : Sym A) (hb : Sym B) : Sym (jordan A B) := by
  have e : transpose (jordan A B) = jordan A B := by
    rw [jordan,transpose_scale,transpose_add,transpose_act,transpose_act,sym_transpose ha,
      sym_transpose hb,add_comm]
  exact fun i j => congrFun (congrFun e j) i

theorem jordan_normal {v : Vec ℝ} {A B : Tensor ℝ} (na : Normal v A) (nb : Normal v B) :
    Normal v (jordan A B) := by
  intro j
  simp only [jordan,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_left_comm (v _) (1/2:ℝ),
    ← mul_sum,mul_add,sum_add_distrib,normal_act na B j,normal_act nb A j]
  ring

def second (v : Vec ℝ) (A B : Tensor ℝ) := cross (1/2) A (symbol v B)

theorem second_eq (v : Vec ℝ) (A B : Tensor ℝ) :
    second v A B = linear v (jordan A B) - raised A (linear v B) := by
  have e : squareJet (1/2) A (symbol v B) = symbol v (jordan A B) := by
    funext i
    have h : symbol v B i = v i • B := rfl
    rw [squareJet,h,scale_act,act_scale,← smul_add,smul_comm]
    rfl
  rw [second,cross,e,linear,linear]

theorem second_sym (v : Vec ℝ) {A B : Tensor ℝ} (ha : Sym A) (hb : Sym B) (k : I) :
    Sym (second v A B k) := by
  intro i j
  rw [second_eq]
  simp only [Pi.sub_apply,linear_sym v (jordan_sym ha hb) k i j,raised,linear_sym v hb _ i j]

theorem second_long {v : Vec ℝ} {A B : Tensor ℝ} (na : Normal v A) (nb : Normal v B) :
    longitudinal v (second v A B) = (-dot v v / 2) • jordan A B := by
  rw [second_eq,show ∀ F G, longitudinal v (F-G) = longitudinal v F - longitudinal v G by
      intro F G; simp only [longitudinal,Pi.sub_apply,smul_sub,sum_sub_distrib],
    linear_long (jordan_normal na nb),raised_long na,sub_zero]

#print axioms contract_linear
#print axioms linear_contract
#print axioms second_long
end Collinear
end ADM.Quantum.EinsteinVertex
