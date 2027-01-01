import SliceWeylModeTrace
import LatticeTTRotation

/-! # Flat Weyl projection of a transverse traceless Fourier mode

S and C stand for the spatial sine and cosine at one event. x, y, z denote
the amplitude and first and second conformal-time derivatives. -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open LatticeTT (Lattice TT freqSq turn)

def lifted (A : Tensor ℝ) : Two
  | some i, some j => A i j
  | _, _ => 0

def scalarDD (p : Lattice) (x y z S C : ℝ) : Two
  | none, none => z*S
  | some i, none | none, some i => y*(p i:ℝ)*C
  | some i, some j => -x*(p i:ℝ)*(p j:ℝ)*S

def outer (H A : Two) : Four := fun i j k l => H i j * A k l

def waveDD (p : Lattice) (A : Tensor ℝ) (x y z S C : ℝ) : Four :=
  outer (scalarDD p x y z S C) (lifted A)

variable {p : Lattice} {A : Tensor ℝ}

theorem lifted_sym (h : Sym A) : Symmetric (lifted A) := by
  rintro (_|i) (_|j) <;> first | rfl | exact h i j

theorem lifted_trace (h : TT p A) : trace flat (lifted A) = 0 := by
  rw [flat_trace]
  simp only [lifted,neg_zero,zero_add]
  exact h.2.1

theorem scalarDD_sym (p : Lattice) (x y z S C : ℝ) :
    Symmetric (scalarDD p x y z S C) := by
  rintro (_|i) (_|j) <;> simp only [scalarDD]
  ring

theorem scalarDD_trace (p : Lattice) (x y z S C : ℝ) :
    trace flat (scalarDD p x y z S C) = -(z + freqSq p * x)*S := by
  rw [flat_trace]
  simp only [scalarDD,freqSq,Fin.sum_univ_three]
  ring

theorem transverse (h : TT p A) (x y z S C : ℝ) (j l : Axis) :
    dot4 flat (scalarDD p x y z S C j) (lifted A l) = 0 := by
  rw [dot4,flat_trace]
  cases l with
  | none => simp [lifted]
  | some l =>
    have hs := h.2.2 l
    simp only [Fin.sum_univ_three] at hs
    cases j with
    | none =>
      simp only [lifted,scalarDD,Fin.sum_univ_three,h.1 l]
      linear_combination y*C*hs
    | some j =>
      simp only [lifted,scalarDD,Fin.sum_univ_three,h.1 l]
      linear_combination -x*(p j:ℝ)*S*hs

theorem ricci_outer {H A : Two} (hs : Symmetric H) (ha : Symmetric A)
    (ht : trace flat A = 0) (hv : ∀ j l, dot4 flat (H j) (A l) = 0) :
    ricci flat (curvature (outer H A)) = (-trace flat H / 2) • A := by
  funext j l
  have he : (fun i k => curvature (outer H A) i j k l) =
      (1/2:ℝ) • ((fun i k => A l i * H j k) + (fun i k => H l i * A j k) -
        A j l • H - H j l • A) := by
    funext i k
    simp only [curvature,outer,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    rw [ha l i,hs l i]; ring
  have h₁ : trace flat (fun i k => A l i * H j k) = 0 :=
    (flat_dual.dot_symm _ _).trans (hv j l)
  have h₂ : trace flat (fun i k => H l i * A j k) = 0 := hv l j
  rw [ricci,he,trace_scale,trace_sub,trace_sub,trace_add,trace_scale,trace_scale,h₁,h₂,ht]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem wave_ricci (h : TT p A) (x y z S C : ℝ) :
    ricci flat (curvature (waveDD p A x y z S C)) =
      ((z + freqSq p * x)*S/2) • lifted A := by
  rw [waveDD,ricci_outer (scalarDD_sym _ _ _ _ _ _) (lifted_sym h.1)
    (lifted_trace h) (transverse h x y z S C),scalarDD_trace]
  congr 1
  ring

theorem wave_scalar (h : TT p A) (x y z S C : ℝ) :
    trace flat (ricci flat (curvature (waveDD p A x y z S C))) = 0 := by
  rw [wave_ricci h,trace_scale,lifted_trace h,mul_zero]

#print axioms transverse
#print axioms wave_ricci
#print axioms wave_scalar
end ADM.Slice.Tidal.Mode
