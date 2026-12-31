import TorusQuadraticCoreDomain
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The graph closure of the particle-capped operator equals the full adjoint graph. -/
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

open scoped InnerProduct

abbrev GraphSpace := WithLp 2 (Space × Space)

def coreGraph (s c : ℝ) (A : Finset Site) (t : ℝ) : Submodule ℂ GraphSpace where
  carrier := {v | (∃ n, ParticleCap v.ofLp.1 n) ∧ Weak s c A t v.ofLp.1 v.ofLp.2}
  zero_mem' := ⟨⟨0,fun _ h => (h rfl).elim⟩,by
    change Weak s c A t 0 0
    intro n v _; simp⟩
  add_mem' := by
    rintro v w ⟨⟨n,hn⟩,hv⟩ ⟨⟨m,hm⟩,hw⟩
    refine ⟨⟨max n m,?_⟩,hv.add hw⟩
    intro μ hμ
    change v.ofLp.1 μ + w.ofLp.1 μ ≠ 0 at hμ
    by_cases h : v.ofLp.1 μ = 0
    · rw [h,zero_add] at hμ
      exact (hm μ hμ).trans (le_max_right _ _)
    exact (hn μ h).trans (le_max_left _ _)
  smul_mem' := by
    rintro a v ⟨⟨n,hn⟩,hv⟩
    refine ⟨⟨n,?_⟩,hv.smul a⟩
    intro μ hμ
    change a • v.ofLp.1 μ ≠ 0 at hμ
    exact hn μ fun h => hμ (by rw [h,smul_zero])

theorem coreGraph_iff (v : GraphSpace) :
    v ∈ coreGraph s c A t ↔ ∃ n, ParticleCap v.ofLp.1 n ∧
      core s c A (n+2) t v.ofLp.1 = v.ofLp.2 := by
  constructor
  · rintro ⟨⟨n,hn⟩,h⟩
    exact ⟨n,hn,(weak_cap s c A t hn).unique h⟩
  · rintro ⟨n,hn,he⟩
    exact ⟨⟨n,hn⟩,he ▸ weak_cap s c A t hn⟩

theorem orthogonal_iff (v : GraphSpace) :
    v ∈ (coreGraph s c A t)ᗮ ↔ Weak s c A t v.ofLp.2 (-v.ofLp.1) := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h n x hx
    have g := h (WithLp.toLp 2 (x, core s c A (n+2) t x))
      ⟨⟨n,hx⟩,weak_cap s c A t hx⟩
    rw [WithLp.prod_inner_apply] at g
    rw [inner_neg_right,eq_neg_iff_add_eq_zero,add_comm]
    exact g
  · intro h w hw
    obtain ⟨n,hn,he⟩ := (coreGraph_iff w).mp hw
    rw [WithLp.prod_inner_apply,← he,h n _ hn,inner_neg_right,add_neg_cancel]

theorem closure_iff (v : GraphSpace) :
    v ∈ (coreGraph s c A t).topologicalClosure ↔ Weak s c A t v.ofLp.1 v.ofLp.2 := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  constructor
  · intro h n x hx
    let y := core s c A (n+2) t x
    let w : GraphSpace := WithLp.toLp 2 (-y,x)
    have hw : w ∈ (coreGraph s c A t)ᗮ := by
      rw [orthogonal_iff]
      change Weak s c A t x (- -y)
      rw [neg_neg]
      exact weak_cap s c A t hx
    have h1 := h _ hw
    rw [WithLp.prod_inner_apply] at h1
    change ⟪-y,v.ofLp.1⟫_ℂ + ⟪x,v.ofLp.2⟫_ℂ = 0 at h1
    rw [inner_neg_left,neg_add_eq_zero] at h1
    exact h1
  · intro h w hw
    have he := ((orthogonal_iff w).mp hw).symm h
    rw [inner_neg_left] at he
    rw [WithLp.prod_inner_apply,← he,add_neg_cancel]

theorem selfadjoint_closure (s c : ℝ) (A : Finset Site) (t : ℝ) (x y : Space) :
    WithLp.toLp 2 (x,y) ∈ (coreGraph s c A t).topologicalClosure ↔
      ∃ v : ↥(hamiltonian s c A t).D, v.val = x ∧ (hamiltonian s c A t).H v = y := by
  rw [closure_iff,hamiltonian_iff]
  rfl

#print axioms coreGraph_iff
#print axioms selfadjoint_closure
end Essential
end ADM.Quantum.Osgood.Quadratic
