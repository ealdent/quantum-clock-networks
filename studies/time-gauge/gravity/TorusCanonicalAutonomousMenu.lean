import TorusCanonicalAutonomousSelector
import TorusCanonicalAutonomousScanner
/-! # A joint program and passive readout of command and records -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {σ φ ι κ τ : Type} [Fintype σ] [Fintype φ] [Fintype ι] [Fintype κ]
  {A : ι → Type} [∀ i, Fintype (A i)]
variable (m : σ → φ → Program A κ) (label : ∀ j, A j → τ)
open scoped Classical

def rack : Deck σ (Panel φ A) →L[ℂ] Deck σ (Panel φ A) := stack fun j => machine (m j)

theorem rack_self : IsSelfAdjoint (rack m) := stack_self fun _ => machine_self _

theorem rack_nonneg (x : Deck σ (Panel φ A)) : 0 ≤ (⟪x,rack m x⟫_ℂ).re :=
  stack_positive (fun i => machine_positive (m i)) x

theorem rack_zero (x : Deck σ (Panel φ A)) :
    rack m x = 0 ↔ ∀ i, machine (m i) (x i) = 0 := stack_zero _ _

def joint (p : σ × τ) : Deck σ (Panel φ A) →L[ℂ] Deck σ (Panel φ A) :=
  select (fun j => record (m j) label p.2) p.1

def direct (σ φ : Type) [Fintype σ] [Fintype φ]
    (label : ∀ j, A j → τ) (p : σ × τ) : Deck σ (Panel φ A) →L[ℂ] Deck σ (Panel φ A) :=
  select (fun _ => screen φ label p.2) p.1

theorem joint_self (p : σ × τ) : IsSelfAdjoint (joint m label p) :=
  select_self (fun j => record_self (m j) label p.2) p.1

theorem joint_commute (p : σ × τ) : Commute (joint m label p) (rack m) :=
  select_commute (fun j => record_commute (m j) label p.2) p.1

theorem joint_positive (p : σ × τ) (x : Deck σ (Panel φ A)) :
    0 ≤ (⟪x,joint m label p x⟫_ℂ).re := by
  rw [joint,select_inner]
  exact record_positive _ _ _ _

theorem joint_total [Fintype τ] (x : Deck σ (Panel φ A)) (hx : rack m x = 0) :
    (∑ p, joint m label p) x = x :=
  select_total (fun j => record (m j) label) x
    (fun j => record_total _ _ _ ((rack_zero m x).mp hx j))

theorem joint_direct (p : σ × τ) (x : Deck σ (Panel φ A)) (hx : rack m x = 0) :
    (⟪x,joint m label p x⟫_ℂ).re = (⟪x,direct σ φ label p x⟫_ℂ).re := by
  rw [joint,direct,select_inner,select_inner]
  exact record_screen _ _ _ _ ((rack_zero m x).mp hx p.1)

theorem direct_self (σ φ : Type) [Fintype σ] [Fintype φ] (p : σ × τ) :
    IsSelfAdjoint (direct σ φ label p) :=
  select_self (fun _ => screen_self φ label p.2) p.1

theorem direct_total (σ φ : Type) [Fintype σ] [Fintype φ] [Fintype τ] :
    ∑ p, direct σ φ label p = 1 := by
  refine ContinuousLinearMap.ext fun x =>
    select_total (fun _ : σ => screen φ label) x (fun j => ?_)
  rw [screen_total]
  rfl

theorem direct_mul (σ φ : Type) [Fintype σ] [Fintype φ] (p q : σ × τ) :
    direct σ φ label p * direct σ φ label q =
      if p = q then direct σ φ label p else 0 := by
  rcases p with ⟨i,t⟩
  rcases q with ⟨j,u⟩
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun k => ?_
  simp only [ContinuousLinearMap.mul_apply,direct,select,stack_at,Prod.mk.injEq]
  by_cases hi : k = i
  · subst k
    by_cases hj : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl,←ContinuousLinearMap.mul_apply,screen_mul]
      by_cases ht : t = u
      · rw [if_pos ht,if_pos ⟨rfl,ht⟩,stack_at,if_pos rfl]
      rw [if_neg ht,if_neg (fun e => ht e.2)]
      rfl
    rw [if_pos rfl,if_neg hj,if_neg (fun (e : i = j ∧ t = u) => hj e.1),
      ContinuousLinearMap.zero_apply,map_zero]
    rfl
  rw [if_neg hi,ContinuousLinearMap.zero_apply]
  split
  · rw [stack_at,if_neg hi]
    rfl
  rfl

#print axioms rack_self
#print axioms rack_nonneg
#print axioms rack_zero
#print axioms joint_self
#print axioms joint_commute
#print axioms joint_positive
#print axioms joint_total
#print axioms joint_direct
#print axioms direct_self
#print axioms direct_total
#print axioms direct_mul

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
