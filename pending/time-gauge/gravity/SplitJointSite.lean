import SplitJointGaussian

/-! # Mixed kinetic vacuum moments by polarization -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

open SplitADM
open SplitWick.Wave.Cube (Frequency side)
open Grid (gram)
attribute [local irreducible] kinetic potential cell A

/-- For symmetric separately additive functions, convergence at order k
on all diagonals entails convergence on all lists of length k. -/
theorem SymmetricAdditive.tendsto {α : Type} [AddCommMonoid α] {k : ℕ}
    {F : ℕ → List α → ℂ} {G : List α → ℂ}
    (hF : ∀ j, SymmetricAdditive (F j)) (hG : SymmetricAdditive G)
    (diag : ∀ a, Tendsto (fun j => F j (List.replicate k a)) atTop
      (𝓝 (G (List.replicate k a)))) (f : Fin k → α) :
    Tendsto (fun j => F j (List.ofFn f)) atTop (𝓝 (G (List.ofFn f))) := by
  have hd : Tendsto
      (fun j => ∑ S ∈ (univ : Finset (Fin k)).powerset, (-1:ℂ)^S.card *
        F j (List.replicate k (∑ i ∈ univ \ S, f i))) atTop
      (𝓝 (∑ S ∈ (univ : Finset (Fin k)).powerset, (-1:ℂ)^S.card *
        G (List.replicate k (∑ i ∈ univ \ S, f i)))) := by
    exact tendsto_finset_sum _ fun S _ => (diag _).const_mul _
  have h₀ : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simpa only [fun j => (hF j).polarization f,hG.polarization f,←mul_assoc,
    inv_mul_cancel₀ h₀,one_mul] using hd.const_mul (k.factorial : ℂ)⁻¹

/-- Weighted sum of the site kinetic variables for one lapse. -/
def siteObservable (j : ℕ) (f : R) :=
  ∑ x, weight f j x • K (W.index j) x

theorem siteObservable_add (j : ℕ) (f g : R) :
    siteObservable j (f+g) = siteObservable j f + siteObservable j g := by
  simp only [siteObservable,weight,sample,map_add,Complex.ofReal_add,mul_add,add_smul,
    sum_add_distrib]

theorem siteObservable_commute (j : ℕ) (f g : R) :
    Commute (siteObservable j f) (siteObservable j g) := by
  obtain ⟨_,h⟩ := kinetic_row
  unfold siteObservable
  refine Commute.sum_left _ _ _ (fun x _ => Commute.sum_right _ _ _ (fun y _ => ?_))
  exact (((h _ (weight f j)).commute x y).smul_left _).smul_right _

/-- Mixed vacuum moment of the commuting site observables. -/
def siteJoint (j : ℕ) (l : List R) : ℂ :=
  Cloud.test 1 1 (l.map (siteObservable j)).prod

theorem siteJoint_symmetric (j : ℕ) : SymmetricAdditive (siteJoint j) where
  perm {s t} h := by
    unfold siteJoint
    apply congrArg (Cloud.test 1 1)
    apply (h.map (siteObservable j)).prod_eq'
    rw [List.pairwise_map]
    exact List.pairwise_of_forall fun f g => siteObservable_commute j f g
  add f g l := by simp only [siteJoint,List.map_cons,List.prod_cons,siteObservable_add,
    add_mul,map_add]

theorem siteJoint_diagonal (f : R) (j k : ℕ) :
    siteJoint j (List.replicate k f) = siteMoment f k j := by
  rw [siteJoint,List.map_replicate,List.prod_replicate]
  rfl

theorem siteJoint_limit {k : ℕ} (f : Fin k → R) :
    Tendsto (fun j => siteJoint j (List.ofFn f)) atTop (𝓝 (joint (List.ofFn f))) := by
  refine SymmetricAdditive.tendsto siteJoint_symmetric joint_symmetric ?_ f
  intro g
  simpa only [siteJoint_diagonal,joint_diagonal] using site_limit g k

#print axioms SymmetricAdditive.tendsto
#print axioms siteObservable
#print axioms siteObservable_add
#print axioms siteObservable_commute
#print axioms siteJoint
#print axioms siteJoint_symmetric
#print axioms siteJoint_diagonal
#print axioms siteJoint_limit
end ADM.Split.Moment
