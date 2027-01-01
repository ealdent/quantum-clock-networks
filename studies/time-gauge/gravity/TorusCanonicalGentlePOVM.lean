import TorusCanonicalCascade
/-! # Recording a finite physical POVM chosen after an ordered Kraus experiment -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Cascade
open scoped Classical InnerProductSpace BigOperators
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open Pair.Sample (ev IsPOVM Positive)
open Trials (Record)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000
variable {ι : Type*} {n : ℕ} {A : ι → End} {y : ↥neutral} {z : ι → ℂ} {δ : ℝ}

/-- The follow-up measurement can have a different number of outcomes at each record. -/
abbrev Joint (m : Record ι n → ℕ) := (r : Record ι n) × Fin (m r)

variable {m : Record ι n → ℕ}

/-- The physical effect for the record and its additional measurement. -/
def jointEffect (A : ι → End) (F : (r : Record ι n) → Fin (m r) → End) (p : Joint m) : End :=
  star (W A p.1) * (F p.1 p.2 * W A p.1)

theorem joint_born (A : ι → End) (F : (r : Record ι n) → Fin (m r) → End)
    (p : Joint m) (y : ↥neutral) :
    ev y (jointEffect A F p) = ev (W A p.1 y) (F p.1 p.2) := by
  rw [Pair.Sample.ev_eq,Pair.Sample.ev_eq,jointEffect,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.mul_apply]

theorem joint_supported {B : Finset Site} (ha : ∀ i, Supported B (A i))
    (hs : ∀ i, Supported B (star (A i))) {F : (r : Record ι n) → Fin (m r) → End}
    (hf : ∀ r j, Supported B (F r j)) (p : Joint m) : Supported B (jointEffect A F p) := by
  have hw : ∀ k : ℕ, ∀ x : Record ι k, Supported B (star (W A x)) := by
    intro k
    induction k with
    | zero =>
      intro x
      rw [W_empty]
      erw [star_one End]
      exact unit_supported _
    | succ k ih =>
      intro x
      obtain ⟨⟨i,r⟩,rfl⟩ := (prefixEquiv ι k).surjective x
      rw [W_prefix]
      erw [star_mul (W A r) (A i)]
      exact (hs i).mul (ih r)
  exact (hw n p.1).mul ((hf _ _).mul (W_supported ha _))

variable {F : (r : Record ι n) → Fin (m r) → End}

theorem joint_marginal (A : ι → End) (hF : ∀ r, IsPOVM (F r)) (r : Record ι n) :
    ∑ j, jointEffect A F ⟨r,j⟩ = effect A r := by
  simp only [jointEffect,← Finset.mul_sum,← Finset.sum_mul,(hF r).total,one_mul,effect]

variable [Fintype ι]

theorem joint_total (hA : ∑ i, star (A i) * A i = 1) (hF : ∀ r, IsPOVM (F r)) :
    ∑ p : Joint m, jointEffect A F p = 1 := by
  rw [Fintype.sum_sigma]
  simp_rw [joint_marginal A hF]
  exact total hA n

theorem joint_povm (hA : ∑ i, star (A i) * A i = 1) (hF : ∀ r, IsPOVM (F r)) :
    IsPOVM (fun k => jointEffect A F ((Fintype.equivFin (Joint m)).symm k)) := by
  refine ⟨fun k => ?_,fun k x => ?_,?_⟩
  · let p := (Fintype.equivFin (Joint m)).symm k
    let X := W A p.1
    let B := F p.1 p.2
    change star (star X * (B * X)) = star X * (B * X)
    erw [star_mul (star X) (B * X),star_mul B X,star_star X]
    rw [show star B = B from (hF p.1).selfadjoint p.2,mul_assoc]
  · rw [joint_born]
    exact (hF _).positive _ _
  · exact ((Fintype.equivFin (Joint m)).symm.sum_comp (jointEffect A F)).trans (joint_total hA hF)

#print axioms joint_born
#print axioms joint_supported
#print axioms joint_marginal
#print axioms joint_povm

end ADM.Quantum.Osgood.Quadratic.Canonical.Cascade
