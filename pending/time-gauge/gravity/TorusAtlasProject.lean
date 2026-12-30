import TorusAtlasProjectDual

/-! # Smooth metric and momentum rates from the continuum Hamiltonian
These are partial sums of **continuum** coordinate rates. The corresponding
finite-chart rates converge as covectors by `TorusAtlasDynamics`. -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Project
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open TorusModuli (basis)
variable {s c : ℝ} {d : State} {A : Tensor R} (u : Atlas s c)

def velocityD (d : State) : Coord →L[ℝ] ℝ :=
  (-4/c) • (fderiv ℝ u.H d).comp TorusAtlas.P

def forceD (d : State) : Coord →L[ℝ] ℝ :=
  -(-4/c) • (fderiv ℝ u.H d).comp TorusAtlas.X

theorem velocity_expanded (h : Ball s u.t d) : Expanded (velocityD u d) := u.velocity_series h
theorem force_expanded (h : Ball s u.t d) : Expanded (forceD u d) := u.force_series h

theorem velocity_iff (h : Ball s u.t d) :
    Rapid (modes (u.velocity d)) ↔ ∃! A : Tensor R, Free A ∧
      ∀ p, avg (pair (frame p) A) = u.velocity d p := by
  have e : u.velocity d = ⇑(velocityD u d) := funext fun _ => rfl
  rw [e]
  exact smooth_iff (velocity_expanded u h)

theorem force_iff (h : Ball s u.t d) :
    Rapid (modes (u.force d)) ↔ ∃! A : Tensor R, Free A ∧
      ∀ p, avg (pair (frame p) A) = u.force d p := by
  have e : u.force d = ⇑(forceD u d) := funext fun _ => rfl
  rw [e]
  exact smooth_iff (force_expanded u h)

theorem velocity_weak (h : Ball s u.t d)
    (hh : ∀ j, avg (pair (basis j) A) = u.velocity d (shearUnit j))
    (hw : ∀ i, avg (pair (atomTT i) A) = u.velocity d (modeUnit i)) (p : Coord) :
    avg (pair (frame p) A) = u.velocity d p :=
  matches_all (velocity_expanded u h) ⟨hh,hw⟩ p

theorem velocity_reconstruction (ha : Free A)
    (hh : ∀ j, avg (pair (basis j) A) = u.velocity d (shearUnit j))
    (hw : ∀ i, avg (pair (atomTT i) A) = u.velocity d (modeUnit i)) (a b : I) :
    SmoothLimit (fun S => sectionD (u.velocity d) S a b) (A a b) :=
  matches_reconstruction ha ⟨hh,hw⟩ a b

theorem force_weak (h : Ball s u.t d)
    (hh : ∀ j, avg (pair (basis j) A) = u.force d (shearUnit j))
    (hw : ∀ i, avg (pair (atomTT i) A) = u.force d (modeUnit i)) (p : Coord) :
    avg (pair (frame p) A) = u.force d p :=
  matches_all (force_expanded u h) ⟨hh,hw⟩ p

theorem force_reconstruction (ha : Free A)
    (hh : ∀ j, avg (pair (basis j) A) = u.force d (shearUnit j))
    (hw : ∀ i, avg (pair (atomTT i) A) = u.force d (modeUnit i)) (a b : I) :
    SmoothLimit (fun S => sectionD (u.force d) S a b) (A a b) :=
  matches_reconstruction ha ⟨hh,hw⟩ a b

#print axioms velocity_iff
#print axioms force_iff
#print axioms velocity_weak
#print axioms force_weak
#print axioms velocity_reconstruction
#print axioms force_reconstruction
end ADM.Quantum.TorusAtlas.Project
