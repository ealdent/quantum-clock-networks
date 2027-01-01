import OrderAlgebra

/-! # Reduction of compatibility to the uniform proper lapse -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

variable {n l : ℤ} {p : Wave}

theorem Theory.zero (B : Theory) : B.op 0 = 0 := by
  rw [Theory.op,H_zero]
  simp only [frame,tilt,left_zero,smul_zero,add_zero]

theorem cancel_br {A B C : Op} (e : br A B = C) {w : Wave} (h : C w = 0) :
    A (B w) = B (A w) :=
  sub_eq_zero.mp ((LinearMap.congr_fun e w).trans h)

theorem constant_of_bracket (U : R → Op) (A : Op) (X : Vec R)
    (k : U 0 = 0) (e : br A (U 1) = Complex.I • U (chart.dir X 1)) (p : Wave) :
    A (U 1 p) = U 1 (A p) := by
  have t : chart.dir X 1 = 0 := ADM.dir_one X
  rw [t,k,smul_zero] at e
  exact cancel_br e (w := p) (by rfl)

theorem constant_family (U : R → Op) (k : U 0 = 0)
    (dh : ∀ X N, br (D X) (U N) = Complex.I • U (chart.dir X N)) :
    ∀ X p, D X (U 1 p) = U 1 (D X p) :=
  fun X p => constant_of_bracket U (D X) X k (dh X 1) p

theorem Theory.constant (B : Theory) :
    ∀ X p, D X (B.op 1 p) = B.op 1 (D X p) :=
  constant_family B.op B.zero B.DH

theorem Theory.compatible (B : Theory) (h : Spatial p) (N M : R) :
    B.op N (B.op M p) = B.op M (B.op N p) := by
  refine cancel_br (B.HH N M) ?_
  rw [LinearMap.smul_apply,shift_vanish h,smul_zero]

theorem pre_D (t : ℝ) (X : Vec R) : pre t * D X = D X * pre t := by
  have e := congrArg (fun A : Op => A * pre t) (Antisym.spatial_conj t X)
  change pre t * D X * pre (-t) * pre t = _ at e
  rw [mul_assoc,←pre_flow.add,neg_add_cancel,pre_flow.unit,mul_one] at e
  exact e

theorem Joint.spatial (h : Joint n l p) (X : Vec R) : Joint n l (D X p) :=
  ⟨h.1.comm (fun t => pre_D t X),h.2.comm (fun s => rho_D s X)⟩

theorem Grade.spatial (h : Grade n p) (X : Vec R) : Grade n (D X p) := by
  induction h with
  | zero => rw [map_zero]; exact zero
  | term h => exact term (h.spatial X)
  | add _ _ u v => rw [map_add]; exact u.add v

theorem Tail.spatial (h : Tail n p) (X : Vec R) : Tail n (D X p) := by
  induction h with
  | zero => rw [map_zero]; exact zero
  | term d h => exact term d (h.spatial X)
  | add _ _ u v => rw [map_add]; exact u.add v

#print axioms Theory.constant
#print axioms Theory.compatible
#print axioms pre_D
#print axioms Tail.spatial
end Order

end ADM.Quantum.Response
