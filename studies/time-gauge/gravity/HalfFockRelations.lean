import HalfFockDerivative

/-! # Commutators on smooth cylinder polynomials -/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped ComplexConjugate
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000

theorem d_add (f g : R) (p : P) : d (f+g) p = d f p + d g p := by
  induction p using polys_induction with
  | constant z => simp only [d_lit,zero_add]
  | add p q ih ik => rw [map_add,map_add,map_add,ih,ik]; abel
  | step a p ih => rw [d_step,d_step,d_step,ih,B_add,add_smul,mul_add]; abel

theorem d_smul (f : R) (t : ℝ) (p : P) : d (t • f) p = (t : ℂ) • d f p := by
  induction p using polys_induction with
  | constant z => simp only [d_lit,smul_zero]
  | add p q ih ik => rw [map_add,map_add,ih,ik,smul_add]
  | step a p ih => rw [d_step,d_step,ih,B_smul,mul_smul,smul_add,mul_smul_comm]

theorem adj_D (X : Vec R) (p : P) : adj (D X p) = -D X (adj p) := by
  induction p using polys_induction with
  | constant z => simp [D_lit]
  | add p q ih ik => simp only [map_add,ih,ik,neg_add]
  | step f p ih =>
    simp only [D_mul,D_field,map_add,adj_mul,map_smulₛₗ,Complex.conj_I,adj_field,ih,
      neg_smul,neg_add]
    ring

theorem d_D (X : Vec R) (f : R) (p : P) :
    d f (D X p) = D X (d f p) - Complex.I • d (transport X f) p := by
  induction p using polys_induction with
  | constant z => simp only [d_lit,D_lit,map_zero,smul_zero,sub_zero]
  | add p q ih ik => simp only [map_add,ih,ik,smul_add]; abel
  | step g p ih =>
    have h : d f (D X (field g)) =
        D X (d f (field g)) - Complex.I • d (transport X f) (field g) := by
      rw [D_field,map_smul,d_field,d_field,d_field,D_lit,skew,zero_sub]
      change Complex.I • (-lit (B g (transport X f))) = _
      rw [smul_neg]
    rw [D_mul,map_add,d_mul,d_mul,h,ih,d_mul,map_add,D_mul,D_mul,d_mul,
      smul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm]
    abel

#print axioms adj_D
#print axioms d_D
end ADM.Quantum.HalfFock
