import WeightConstraint
import AlgebraicDual
import WeightOrigin

/-! # Exact hypersurface deformations on a proper test space -/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ
set_option maxHeartbeats 940000
set_option synthInstance.maxHeartbeats 190000

variable {G : L → Prop} {r : L → ℝ}

namespace Stable
variable (h : Stable G r) (u : Interaction) (Λ : ℝ) (N M : R) (X Y : Vec R)
include h in
theorem proper : domain G ≠ ⊤ := by
  intro all
  have hp (p : Wave) : p ∈ domain G := by rw [all]; trivial
  let j : Wave →ₗ[ℂ] domain G := {
    toFun p := ⟨p,hp p⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have e := Algebraic.no_dual ((evalAt h.consistent).comp j) (.const 0) 0
    (fun N p => (h.normal_silent _ _ N (hp p)).value _)
  have f : evalAt h.consistent ⟨seed,seed_mem _⟩ = 0 := LinearMap.congr_fun e seed
  rw [evalAt_seed] at f
  exact one_ne_zero f

def normalOp : Module.End ℂ (domain G) :=
  (H u Λ N).restrict (p := domain G) fun _ hp => (h.normal_silent u Λ N hp).mem

def tangentOp : Module.End ℂ (domain G) :=
  (D X).restrict (p := domain G) fun _ hp => (h.tangent_silent X hp).mem

def deformOp : Module.End ℂ (domain G) :=
  (S N M).restrict (p := domain G) fun _ hp => (h.deform_silent N M hp).mem

/-- We compare after the injective subtype inclusion into the original domain. -/
theorem hh (p : domain G) :
    (h.normalOp u Λ N (h.normalOp u Λ M p)).val -
      (h.normalOp u Λ M (h.normalOp u Λ N p)).val =
      Complex.I • (h.deformOp N M p).val :=
  LinearMap.congr_fun (HH u Λ N M) p.val

theorem dh (p : domain G) :
    (h.tangentOp X (h.normalOp u Λ N p)).val -
      (h.normalOp u Λ N (h.tangentOp X p)).val =
      Complex.I • (h.normalOp u Λ (chart.dir X N) p).val :=
  LinearMap.congr_fun (DH u Λ N X) p.val

theorem dd (p : domain G) :
    (h.tangentOp X (h.tangentOp Y p)).val - (h.tangentOp Y (h.tangentOp X p)).val =
      Complex.I • (h.tangentOp (chart.br X Y) p).val :=
  LinearMap.congr_fun (DD X Y) p.val

theorem simultaneous :
    ∃ j : ↥(domain G) →ₗ[ℂ] ℂ, j ⟨seed,seed_mem _⟩ = 1 ∧
      (∀ u Λ N, j.comp (h.normalOp u Λ N) = 0) ∧
      (∀ X, j.comp (h.tangentOp X) = 0) ∧ (∀ N M, j.comp (h.deformOp N M) = 0) :=
  ⟨evalAt h.consistent,evalAt_seed h.consistent,
    fun u Λ N => LinearMap.ext fun p => (h.normal_silent u Λ N p.property).value _,
    fun X => LinearMap.ext fun p => (h.tangent_silent X p.property).value _,
    fun N M => LinearMap.ext fun p => (h.deform_silent N M p.property).value _⟩
end Stable

theorem odd_stable : Stable Odd (fun _ => 0) where
  consistent ha hb e := origin_eq ha hb e
  zero := ⟨⟨0,by simp [Eigen]⟩,rfl⟩
  shift X _ ha := ⟨ha.shift X,rfl⟩
  metricShift N M _ ha := ⟨ha.deform N M,rfl⟩
  contraction N _ _ ha hb := ⟨ha.contract N hb,rfl⟩
  potential u Λ N := by
    obtain ⟨a,b,ha,hb,e⟩ := split_potential u Λ N
    exact ⟨a,b,⟨ha,rfl⟩,⟨hb,rfl⟩,e⟩

#print axioms Stable.proper
#print axioms Stable.hh
#print axioms Stable.dh
#print axioms Stable.dd
#print axioms Stable.simultaneous
#print axioms odd_stable
end ADM.Quantum.Weight
