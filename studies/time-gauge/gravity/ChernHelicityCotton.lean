import ChernHelicityBlock

/-! # The full flat Chern–Simons Hessian on transverse tensor profiles

The second variation is tested against arbitrary metric and scalar data.
Spatial integration by parts identifies the resulting field without
projecting the output onto the two input polarizations. -/
noncomputable section
namespace ADM.Quantum.Chern.Helicity
open TorusSpace Wheeler HJ ADM.Chern
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

variable {S : Type} [CommRing S] [Algebra ℝ S] {C : Chart S}

theorem Axial.diff {x : S} (hx : Axial C x) : Axial C (C.d 0 x) := by
  intro i hi
  rw [C.commute,hx i hi,map_zero]

private def axialTest (C : Chart S) (x y : S) (w : Tensor S) : S :=
  C.d 0 (C.d 0 y) * (C.d 0 (w 1 1) - C.d 0 (w 2 2) - C.d 1 (w 1 0) + C.d 2 (w 2 0)) -
  C.d 0 (C.d 0 x) * (C.d 0 (w 2 1) + C.d 0 (w 1 2) - C.d 1 (w 2 0) - C.d 2 (w 1 0))

private theorem mixed_shear {x y : S} {w : Tensor S} (hx : Axial C x) (hy : Axial C y)
    (hw : Sym w) :
    2 * mixed C (firstKind C (shear x y)) (firstKind C w) = axialTest C x y w := by
  rw [shear_rate hx hy]
  calc
    _ = (2 * half S)^2 * axialTest C x y w := by
      simp [mixed,cyc,tr,diag,Family.coeff,slice,dT,act,Fin.sum_univ_three,firstKind,
        axialTest,Derivation.leibniz,smul_eq_mul,d_half,hx.diff 1 (by decide),
        hx.diff 2 (by decide),hy.diff 1 (by decide),hy.diff 2 (by decide),
        hw 0 1, hw 0 2, hw 1 2]
      ring
    _ = _ := by rw [two_half,one_pow,one_mul]

private theorem by_parts (i : I) (a b : R) :
    avg (a * chart.d i b) = -avg (chart.d i a * b) := by
  have h := stokes i (a*b)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b,map_add] at h
  exact eq_neg_of_add_eq_zero_left h

def third (x : R) := chart.d 0 (chart.d 0 (chart.d 0 x))

private theorem integrated {x y : R} (hx : Axial chart x) (hy : Axial chart y)
    (w : Tensor R) : avg (axialTest chart x y w) = avg (pair (shear (-(third y)) (third x)) w) := by
  have hn (a b : R) : avg (-a * b) = -avg (a * b) := by
    rw [← map_neg]
    congr 1
    apply eval_ext
    intro p
    simp only [map_neg,map_mul,neg_mul]
  simp [axialTest,mul_sub,mul_add,map_sub,map_add,by_parts,
    hx.diff.diff 1 (by decide),hx.diff.diff 2 (by decide),
    hy.diff.diff 1 (by decide),hy.diff.diff 2 (by decide),
    pair,shear,Fin.sum_univ_three,third,hn]
  ring

theorem hessian_shear_field {x y : R} (hx : Axial chart x) (hy : Axial chart y) :
    region.hess (flat 0) label (pack (shear x y,0)) = pack (shear (-(third y)) (third x),0) := by
  apply hessian_field (shear_sym _ _) (shear_sym _ _)
  intro w hw
  rw [← integrated hx hy,← mixed_shear hx hy hw,two_mul,two_mul,map_add]

#print axioms hessian_shear_field
end ADM.Quantum.Chern.Helicity
