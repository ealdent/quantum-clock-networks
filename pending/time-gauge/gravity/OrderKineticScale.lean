import OrderKineticBase

/-! # The proper scalar kinetic operator has joint scaling degree zero -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value
open Wheeler.Poly (ev gamma kin)

theorem scalarK_pair_scale (t : ℝ) (z : Q) (a b : L) :
    v₀ (path z t) (scalarKernel.N a b) =
      v₀ z (scalarKernel.N (pull t a) (pull t b)) := by
  have e (p : Fields J) : jac t p none = Real.exp (-t) • p none := rfl
  rw [scalarK_gamma,scalarK_gamma,pull_mom,pull_mom,e,e,← nu_sq,← nu_sq,path_nu,
    pow_two,pow_two]
  simp only [smul_mul_assoc,mul_smul_comm]

theorem scalarK_gamma_poly (t : ℝ) (z : Q) (p q : Poly L) :
    ev (v₀ (path z t)) (gamma scalarKernel.N p q) =
      ev (v₀ z) (gamma scalarKernel.N (labels t p) (labels t q)) := by
  induction p with
  | lit => simp [labels]
  | atom a =>
    induction q with
    | atom b => exact scalarK_pair_scale t z a b
    | lit => simp [labels]
    | add _ _ i j =>
      simp only [labels,Poly.ev_gamma_add_right] at i j ⊢
      rw [i,j]
    | mul _ _ i j =>
      simp only [labels,Poly.ev_gamma_mul_right,labels_ev] at i j ⊢
      rw [i,j]
  | add _ _ i j =>
    rw [labels,Poly.ev_gamma_add_left,Poly.ev_gamma_add_left,i,j]
  | mul _ _ i j =>
    rw [labels,Poly.ev_gamma_mul_left,Poly.ev_gamma_mul_left,labels_ev,labels_ev,i,j]

theorem scalarK_poly (t : ℝ) (z : Q) (p : Poly L) :
    ev (v₀ (path z t)) (kin scalarKernel.N p) =
      ev (v₀ z) (kin scalarKernel.N (labels t p)) := by
  induction p with
  | lit | atom => simp [labels]
  | add _ _ i j => rw [labels,Poly.ev_kin_add,Poly.ev_kin_add,i,j]
  | mul _ _ i j =>
    rw [labels,Poly.ev_kin_mul,Poly.ev_kin_mul,labels_ev,labels_ev,i,j,scalarK_gamma_poly]

theorem pre_scalarK (t : ℝ) : pre t * scalarK = scalarK * pre t := by
  apply LinearMap.ext
  intro p
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  apply Subtype.ext
  funext z
  rw [Module.End.mul_apply,Module.End.mul_apply,pre_at,pre_wave,scalarK,Calculus.H_wave,
    Calculus.H_wave]
  simp only [Domain.wave,Domain.amp,Poly.ev_H,show scalarKernel.U = 0 from rfl,
    HJ.value_zero,scalarK_poly,zero_mul]

theorem scalarK_degree {l : ℤ} {p : Wave} (h : Eigen rho 1 l p) :
    Eigen rho 1 (l-2) (scalarK p) := by
  intro s
  have e : rho s (scalarK p) = ex (-2*s) • scalarK (rho s p) :=
    LinearMap.congr_fun (rho_scalarK s) p
  rw [e,h s,map_smul,smul_smul,character,character,ex_add,Int.cast_sub,
    Int.cast_ofNat,one_mul,one_mul]
  congr 2
  ring

theorem scalarK_joint {n l : ℤ} {p : Wave} (h : Joint n l p) :
    Joint n (l-2) (scalarK p) := ⟨h.1.comm pre_scalarK,scalarK_degree h.2⟩

#print axioms scalarK_pair_scale
#print axioms pre_scalarK
#print axioms scalarK_degree
#print axioms scalarK_joint

end ADM.Quantum.Response.Order
