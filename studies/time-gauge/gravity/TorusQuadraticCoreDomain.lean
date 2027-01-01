import TorusQuadraticCoreSymmetry
import SliceGraphBase

/-! The unique self-adjoint realization at fixed time, in the graph convention
already used for densely defined Hamiltonians in the slice calculus. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open AntiWick (basis basis_left basis_right)
open AntiWick.Infinite (AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
open ContinuousLinearMap (adjoint)
variable {x y : Space} {n N d : ℕ} {i j : AllMode} {μ : AllOcc}
namespace Essential
variable {m : ℕ} {A : Finset Site} {x' y' : Space}

theorem Weak.add (hx : Weak s c A t x x') (hy : Weak s c A t y y') :
    Weak s c A t (x+y) (x'+y') := by
  intro n v hv
  rw [inner_add_right,inner_add_right,hx n v hv,hy n v hv]

theorem Weak.smul (hx : Weak s c A t x x') (a : ℂ) :
    Weak s c A t (a • x) (a • x') := by
  intro n v hv
  rw [inner_smul_right,inner_smul_right,hx n v hv]

def maximalDomain (s c : ℝ) (A : Finset Site) (t : ℝ) : Submodule ℂ Space where
  carrier := {x | ∃ x', Weak s c A t x x'}
  zero_mem' := ⟨0,by intro n v _; simp⟩
  add_mem' := by
    rintro x y ⟨x',hx⟩ ⟨y',hy⟩
    exact ⟨_,hx.add hy⟩
  smul_mem' := by
    rintro a x ⟨x',hx⟩
    exact ⟨_,hx.smul a⟩

theorem cap_mem (s c : ℝ) (A : Finset Site) (t : ℝ) (hx : ParticleCap x n) :
    x ∈ maximalDomain s c A t := ⟨_,weak_cap s c A t hx⟩

def operator (s c : ℝ) (A : Finset Site) (t : ℝ) :
    ↥(maximalDomain s c A t) →ₗ[ℂ] Space where
  toFun v := Classical.choose v.property
  map_add' v w := (show Weak s c A t _ _ from Classical.choose_spec (v+w).property).unique
    ((show Weak s c A t _ _ from Classical.choose_spec v.property).add
      (Classical.choose_spec w.property))
  map_smul' a v := (show Weak s c A t _ _ from Classical.choose_spec (a • v).property).unique
    ((show Weak s c A t _ _ from Classical.choose_spec v.property).smul a)

theorem operator_weak (v : ↥(maximalDomain s c A t)) :
    Weak s c A t v.val (operator s c A t v) := Classical.choose_spec v.property

theorem operator_cap (s c : ℝ) (A : Finset Site) (t : ℝ) (hx : ParticleCap x n) :
    operator s c A t ⟨x,cap_mem s c A t hx⟩ = core s c A (n+2) t x :=
  (operator_weak _).unique (weak_cap s c A t hx)

theorem maximal_dense (s c : ℝ) (A : Finset Site) (t : ℝ) :
    Dense (maximalDomain s c A t : Set Space) := by
  intro v
  exact mem_closure_of_tendsto (stop_tendsto v)
    (Eventually.of_forall fun n => cap_mem s c A t (stop_cap n v))

def hamiltonian (s c : ℝ) (A : Finset Site) (t : ℝ) : ADM.Slice.Hamiltonian Space where
  D := maximalDomain s c A t
  H := operator s c A t
  dense := maximal_dense s c A t
  symm v w := (operator_weak v).symm (operator_weak w)
  maximal x y h := by
    have hx : Weak s c A t x y := by
      intro n v hv
      have h1 := h ⟨v,cap_mem s c A t hv⟩
      rwa [operator_cap s c A t hv] at h1
    exact ⟨⟨x,y,hx⟩,rfl,(operator_weak _).unique hx⟩

theorem hamiltonian_iff {s c : ℝ} {A : Finset Site} {t : ℝ} {x y : Space} :
    (∃ v : ↥(hamiltonian s c A t).D, v.val = x ∧ (hamiltonian s c A t).H v = y) ↔
      Weak s c A t x y := by
  constructor
  · rintro ⟨v,rfl,rfl⟩
    exact operator_weak v
  · intro hx
    exact ⟨⟨x,y,hx⟩,rfl,(operator_weak _).unique hx⟩

#print axioms operator_cap
#print axioms hamiltonian
#print axioms hamiltonian_iff
end Essential
end ADM.Quantum.Osgood.Quadratic
