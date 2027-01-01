import DeSitterWickAngular
import TensorCubicQuadrature

/-! # The real TT Einstein cubic on all occupation levels -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


open Triad (Side)
open HJ.TensorCubic (side signs)
variable (e : Catalog) (c t : ℝ) (g : Triad) (w : Pattern)

def vertex (R : Side → Side → Side → Space) :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2,
    (HJ.TensorCubic.coefficient g i j l : ℂ) • R (side i) (side j) (side l)

theorem vertex_eq (R : Side → Side → Side → Space) :
    vertex g R = (V g : ℂ) • (R .cos .cos .cos - R .sin .sin .cos +
      R .sin .cos .sin + R .cos .sin .sin) := by
  simp [vertex,Fin.sum_univ_two,signs,side,smul_add,smul_sub]
  abel

theorem directional :
    vertex g (fun a b d => triple e c t g a b d w) =
    ∑ j : Signs, ∑ p : Bool, ∑ q : Bool, ∑ r : Bool,
      (V g : ℂ) • angular p q r • stripped e c t g w j p q r := by
  rw [vertex_eq]
  simp only [separate,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    ← sub_smul,← add_smul,Finset.smul_sum,angular]

theorem paired (j : Signs) (p : Bool) :
    (V g:ℂ) • oriented p (4 * Triad.factor) • stripped e c t g w j p p (!p) =
    prepare e c t (entry e g p j w (instant c t g j)) := by
  simp only [entry,rung,instant,stripped,leg,baseKet,map_smul,smul_smul,target,ladder,
    Complex.ofReal_mul,Triad.i,Triad.j,Triad.l,siteK_at]
  congr 1
  cases p <;> simp [oriented] <;> ring

theorem vertex_on_basis :
    vertex g (fun a b d => triple e c t g a b d w) =
      prepare e c t (monomial e g w (instant c t g)) := by
  rw [directional,monomial,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [angular_value]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single (!p)]
    · rw [if_pos ⟨rfl,rfl⟩]; exact paired e c t g w j p
    · intro r _ hr
      simp [hr]
    · simp
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

#print axioms directional
#print axioms vertex_on_basis
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
