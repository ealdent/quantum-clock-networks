import OrderSplit
import ScalarScale

/-! # The two integer gradings and the asymptotic filtration -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

variable {n k l : ℤ} {p q : Wave}

def scalarPoly : Submodule ℂ Wave where
  carrier := {p | Spectrum 1 (fun _ => True) (fun s => forget (rho s p))}
  zero_mem' := by
    change Spectrum 1 _ (fun s => forget (rho s 0))
    simp only [map_zero]
    exact Spectrum.zero
  add_mem' := by
    intro p q h k
    change Spectrum 1 _ (fun s => forget (rho s (p+q)))
    simp only [map_add]
    exact Spectrum.add h k
  smul_mem' := by
    intro b p h
    change Spectrum 1 _ (fun s => forget (rho s (b • p)))
    simp only [map_smul]
    exact Spectrum.map h (b • LinearMap.id)

def rawPre (t : ℝ) : Values →ₗ[ℂ] Values where
  toFun f z := f (path z t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem scalarPoly_pre (t : ℝ) (p : Wave) (h : p ∈ scalarPoly) : pre t p ∈ scalarPoly := by
  change Spectrum 1 _ (fun s => forget (rho s (pre t p)))
  have e (s : ℝ) : rho s (pre t p) = pre t (rho s p) := LinearMap.congr_fun (rho_pre s t) p
  simp only [e]
  exact Spectrum.map h (rawPre t)

def Joint (n l : ℤ) (p : Wave) := Eigen pre (-1/3) n p ∧ Eigen rho 1 l p

inductive Grade (n : ℤ) : Wave → Prop
  | zero : Grade n 0
  | term {l : ℤ} {p : Wave} (h : Joint n l p) : Grade n p
  | add {p q : Wave} (u : Grade n p) (v : Grade n q) : Grade n (p+q)

inductive Tail (n : ℤ) : Wave → Prop
  | zero : Tail n 0
  | term {k : ℤ} {p : Wave} (h : n ≤ k) (g : Grade k p) : Tail n p
  | add {p q : Wave} (u : Tail n p) (v : Tail n q) : Tail n (p+q)

theorem Grade.eigen (h : Grade n p) : Eigen pre (-1/3) n p := by
  induction h with
  | zero => exact (stabilizer pre (-1/3) n).zero_mem
  | term h => exact h.1
  | add _ _ u v => exact u.add v

theorem Grade.of_scalar (hp : p ∈ scalarPoly) (e : Eigen pre (-1/3) n p) : Grade n p := by
  apply scalar_flow.split (stabilizer pre (-1/3) n) _ e hp Grade.zero (fun a b => a.add b)
  · exact fun _ _ _ v k => Grade.term ⟨v,k⟩
  · intro y hy
    exact Eigen.comm hy fun t => (rho_pre 1 t).symm

theorem of_spectra (hp : p ∈ scalarPoly)
    (e : Spectrum (-1/3) (fun k => n ≤ k) (fun t => forget (pre t p))) :
    Tail n p :=
  pre_flow.split scalarPoly (scalarPoly_pre 1) hp e Tail.zero (fun a b => a.add b)
    (fun _ hk _ hv he => Tail.term hk (Grade.of_scalar hv he))

#print axioms Grade.of_scalar
#print axioms of_spectra
end Order

end ADM.Quantum.Response
