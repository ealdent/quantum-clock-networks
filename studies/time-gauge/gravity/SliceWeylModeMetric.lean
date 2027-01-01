import SliceWeylModeJet
import SliceWeylModeDerivative

/-! # The spacetime tensor is evaluated on a genuinely differentiated metric

The perturbed spatial part is a²(δ + e x(t) A sin(p·y+r)).
The time coordinate in the metric is η, parametrized by t. -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open TorusSpace HJ.Flow
open LatticeTT (Lattice TT)
variable {c k : ℝ}

def perturb (f : DeSitter.Mode c k) (p : Lattice) (A : Tensor ℝ) (r t : ℝ) (y : Point) : Two :=
  amplitude f p r t y • lifted A

def perturbD (f : DeSitter.Mode c k) (p : Lattice) (A : Tensor ℝ) (r t : ℝ) (y : Point) : Three :=
  fun a => amplitudeD f p r t y a • lifted A

def perturbDD (f : DeSitter.Mode c k) (p : Lattice) (A : Tensor ℝ) (r t : ℝ) (y : Point) : Four :=
  outer (amplitudeDD f p r t y) (lifted A)

theorem perturb_sym (f : DeSitter.Mode c k) (p : Lattice) {A : Tensor ℝ} (h : Sym A)
    (r t : ℝ) (y : Point) : Symmetric (perturb f p A r t y) := by
  intro i j
  simp only [perturb,Pi.smul_apply,smul_eq_mul,lifted_sym h i j]

theorem perturbD_sym (f : DeSitter.Mode c k) (p : Lattice) {A : Tensor ℝ} (h : Sym A)
    (r t : ℝ) (y : Point) (a : Axis) : Symmetric (perturbD f p A r t y a) := by
  intro i j
  simp only [perturbD,Pi.smul_apply,smul_eq_mul,lifted_sym h i j]

/-- Metric in conformal coordinates, without imposing Einstein's equation at
nonzero perturbation amplitude. -/
def spacetime (f : DeSitter.Mode c k) (p : Lattice) (A : Tensor ℝ) (r e t : ℝ) (y : Point) : Two :=
  size c t ^ 2 • metric (perturb f p A r t y) e

def raised (f : DeSitter.Mode c k) (p : Lattice) (A : Tensor ℝ) (r e t : ℝ) (y : Point) : Two :=
  (size c t ^ 2)⁻¹ • inverse (perturb f p A r t y) e

theorem Dual.scale {g b : Two} (h : Dual g b) {s : ℝ} (hs : s ≠ 0) :
    Dual (s • g) (s⁻¹ • b) := by
  refine ⟨fun i j => ?_,fun i j => ?_,fun i j => ?_⟩
  · simp only [Pi.smul_apply,h.sym i j]
  · simp only [Pi.smul_apply,h.inv i j]
  · rw [← h.cancel i j]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp

theorem spacetime_dual (f : DeSitter.Mode c k) (p : Lattice) {A : Tensor ℝ} (h : Sym A)
    (r t : ℝ) (y : Point) :
    ∀ᶠ e in 𝓝 (0:ℝ), Dual (spacetime f p A r e t y) (raised f p A r e t y) := by
  filter_upwards [dual_near (perturb_sym f p h r t y)] with e he
  exact he.scale (pow_ne_zero 2 (size_pos c t).ne')

/-- Partial derivatives and Hessian of this metric component. -/
theorem spacetime_jet (f : DeSitter.Mode c k) (p : Lattice) (A : Tensor ℝ) (r e : ℝ)
    (i j : Axis) :
    IsJet c (fun t y => spacetime f p A r e t y i j)
      (fun t y a => size c t ^ 2 * rescaledD (metric (perturb f p A r t y) e)
        (logD c t) (e • perturbD f p A r t y) a i j)
      (fun t y a b => size c t ^ 2 * rescaledDD (metric (perturb f p A r t y) e)
        (logD c t) (logDD c t) (e • perturbD f p A r t y) (e • perturbDD f p A r t y) a b i j) := by
  have h := (scale_jet c).mul
    ((((wave_jet f p r).mul_const (lifted A i j)).const_mul e).const_add (flat i j))
  convert h using 1
  · funext t y a
    simp only [rescaledD,metric,perturb,perturbD,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  · funext t y a b
    simp only [rescaledDD,metric,perturb,perturbD,perturbDD,outer,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring

def firstAt (c : ℝ) (g : ℝ → Point → Two) (t : ℝ) (y : Point) : Three :=
  fun a i j => diff c a (fun t y => g t y i j) t y

def secondAt (c : ℝ) (g : ℝ → Point → Two) (t : ℝ) (y : Point) : Four :=
  fun a b i j => diff c a (diff c b (fun t y => g t y i j)) t y

theorem first_spacetime (f : DeSitter.Mode c k) (p : Lattice) (A : Tensor ℝ) (r e t : ℝ)
    (y : Point) :
    firstAt c (spacetime f p A r e) t y = size c t ^ 2 •
      rescaledD (metric (perturb f p A r t y) e) (logD c t) (e • perturbD f p A r t y) := by
  funext a i j
  rw [firstAt,((spacetime_jet f p A r e i j).first a).eq]
  rfl

theorem second_spacetime (f : DeSitter.Mode c k) (p : Lattice) (A : Tensor ℝ) (r e t : ℝ)
    (y : Point) :
    secondAt c (spacetime f p A r e) t y = size c t ^ 2 •
      rescaledDD (metric (perturb f p A r t y) e) (logD c t) (logDD c t)
        (e • perturbD f p A r t y) (e • perturbDD f p A r t y) := by
  funext a b i j
  rw [secondAt,(spacetime_jet f p A r e i j).dd a b]
  rfl

def spacetimeWeyl (f : DeSitter.Mode c k) (p : Lattice) (A : Tensor ℝ)
    (r t : ℝ) (y : Point) (e : ℝ) : Four :=
  field (spacetime f p A r e t y) (raised f p A r e t y)
    (firstAt c (spacetime f p A r e) t y) (secondAt c (spacetime f p A r e) t y)

theorem spacetimeWeyl_eq (f : DeSitter.Mode c k) (p : Lattice) (A : Tensor ℝ)
    (r t : ℝ) (y : Point) (e : ℝ) :
    spacetimeWeyl f p A r t y e = physical (size c t ^ 2) (logD c t) (logDD c t)
      (perturb f p A r t y) (perturbD f p A r t y) (perturbDD f p A r t y) e := by
  rw [spacetimeWeyl,first_spacetime,second_spacetime]
  rfl

theorem spacetimeWeyl_zero (f : DeSitter.Mode c k) (p : Lattice) (A : Tensor ℝ)
    (r t : ℝ) (y : Point) : spacetimeWeyl f p A r t y 0 = 0 := by
  rw [spacetimeWeyl_eq,physical_zero _ (pow_ne_zero 2 (size_pos c t).ne')]

theorem spacetimeWeyl_deriv (f : DeSitter.Mode c k) (p : Lattice) {A : Tensor ℝ} (h : Sym A)
    (r t : ℝ) (y : Point) (i j l m : Axis) :
    HasDerivAt (fun e => spacetimeWeyl f p A r t y e i j l m)
      (size c t ^ 2 * linear (perturbDD f p A r t y) i j l m) 0 := by
  simp only [spacetimeWeyl_eq]
  exact physical_derivative (perturb_sym f p h r t y) (perturbD_sym f p h r t y) _
    (pow_ne_zero 2 (size_pos c t).ne') _ _ _ _ _ _

#print axioms spacetime_dual
#print axioms spacetime_jet
#print axioms spacetimeWeyl_zero
#print axioms spacetimeWeyl_deriv
end ADM.Slice.Tidal.Mode
