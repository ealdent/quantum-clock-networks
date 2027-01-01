import EinsteinCollinearBase

/-! # The inverse metric term in the ordered cubic kernel -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset LatticeTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

namespace Collinear

theorem add_pair (A B C : Tensor ℝ) : pair (A+B) C = pair A C + pair B C := by
  rw [pair_comm,pair_add,pair_comm C A,pair_comm C B]

theorem sub_pair (A B C : Tensor ℝ) : pair (A-B) C = pair A C - pair B C := by
  rw [pair_comm,pair_sub,pair_comm C A,pair_comm C B]

theorem scale_pair (x : ℝ) (A B : Tensor ℝ) : pair (x • A) B = x * pair A B := by
  rw [pair_comm,pair_mul,pair_comm]

theorem normal_pair' {v : Vec ℝ} {A : Tensor ℝ} (ha : Sym A) (hn : Normal v A)
    (x : Vec ℝ) : pair A (outer v x) = 0 := by
  rw [← outer_flip,pair_transpose,sym_transpose ha,normal_pair ha hn]

theorem block_linear {v : Vec ℝ} {B C : Tensor ℝ} (hb : Sym B) (hc : Sym C)
    (nb : Normal v B) (nc : Normal v C) :
    block (linear v B) (linear v C) =
      (pair B C / 4) • outer v v - (dot v v / 2) • act B C := by
  funext i j
  have e : dot (B i) (C j) = act B C i j := by
    simp only [dot,act,hc j _]
  have nn : dot (B i) v = 0 := by rw [dot_comm,normal_dot hb nb]
  rw [block,linear_slice v hb,linear_slice v hc]
  simp only [transpose_scale,transpose_sub,transpose_add,outer_flip,sym_transpose hc,
    scale_pair,sub_pair,add_pair,pair_mul,pair_sub,pair_add,outer_outer,nn,
    normal_dot hc nc,normal_pair hb nb,normal_pair' hb nb,
    pair_comm (outer _ _) C,normal_pair hc nc,normal_pair' hc nc,e]
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,outer]
  ring

/-- The inverse metric term has twice the magnitude and the opposite sign
of each of the two connection corrections. -/
theorem inverse {v : Vec ℝ} {A B C : Tensor ℝ} (ha : Sym A) (hb : Sym B) (hc : Sym C)
    (na : Normal v A) (nb : Normal v B) (nc : Normal v C) (tb : diag B = 0) :
    contract (-A) (linear v B) (linear v C) = (dot v v/2) * pair A (act B C) := by
  rw [contract_block _ _ _ (linear_sym v hc) (by intro k; rw [linear_trace v hb tb,zero_mul]),
    block_linear hb hc nb nc,show -A = (-1:ℝ) • A by simp,scale_pair,
    pair_sub,pair_mul,pair_mul,normal_pair ha na]
  ring

#print axioms block_linear
#print axioms inverse
end Collinear
end ADM.Quantum.EinsteinVertex
