import HalfRepresentation
import HalfPhysical

/-!
# Dual solutions on the actual half-density ADM tests

First identify solutions that vanish on the kernel of the kinematical
realization. No continuity on polynomials is imposed.
-/
noncomputable section
namespace ADM.Quantum.Half.Dual
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 225000
set_option maxHeartbeats 1050000

variable {u : Interaction} {Λ : ℝ} (s : Reference (effective u Λ))

abbrev State (u : Interaction) (Λ : ℝ) := Tests u Λ →ₗ[ℂ] ℂ

def point : State u Λ := HalfFock.origin.comp (reduce s)

def Normal (ℓ : State u Λ) := ∀ N p, ℓ (normalOp s N p) = 0
def Spatial (ℓ : State u Λ) := ∀ X p, ℓ (spatialOp s X p) = 0
def Joint (ℓ : State u Λ) :=
  Normal s ℓ ∧ Spatial s ℓ ∧ ∀ N M p, ℓ (structureOp s N M p) = 0

def Descends (ℓ : State u Λ) := ∀ p, Jmap s p = 0 → ℓ p = 0

theorem point_apply (p : Tests u Λ) : point s p = (reduce s p).val 0 := rfl
theorem point_one : point s (start _) = 1 := by
  rw [point,LinearMap.comp_apply,reduce_unit,HalfFock.origin_one]

theorem point_positive : SquarePositive (point s) := evalAt_squares (coordinate_ok s 0)

theorem point_joint : Joint s (point s) := by
  refine ⟨?_,?_,?_⟩
  · intro N p
    rw [point,LinearMap.comp_apply,normal_image,HalfFock.origin_normal]
  · intro X p
    rw [point,LinearMap.comp_apply,spatial_image,HalfFock.origin_D]
  · intro N M p
    rw [point,LinearMap.comp_apply,structure_image,map_zero]

theorem point_descends : Descends s (point s) := by
  intro p hp
  rw [point,LinearMap.comp_apply,(J_kernel s).mp hp,map_zero]

theorem map_sub_test {E : Type} [AddCommGroup E] [Module ℂ E]
    (L : Tests u Λ →ₗ[ℂ] E) (x y : Tests u Λ) : L (x-y) = L x - L y := by
  have e : x-y = x + (-1:ℂ) • y := by
    apply OrderTest.ext
    intro z
    change x.val.val z - y.val.val z = x.val.val z + (-1:ℂ) * y.val.val z
    ring
  rw [e,map_add,map_smul,neg_one_smul,sub_eq_add_neg]

theorem descends_iff (ℓ : State u Λ) :
    Descends s ℓ ↔ ∃! L : HalfFock.P →ₗ[ℂ] ℂ, ℓ = L.comp (reduce s) := by
  obtain ⟨i,hi⟩ := LinearMap.exists_rightInverse_of_surjective (reduce s)
    (LinearMap.range_eq_top.mpr (reduce_onto s))
  have e (p : HalfFock.P) : reduce s (i p) = p := LinearMap.congr_fun hi p
  constructor
  · intro h
    refine ⟨ℓ.comp i,?_,?_⟩
    · apply LinearMap.ext
      intro p
      have t := h (p - i (reduce s p)) ((J_kernel s).mpr (by rw [map_sub_test (reduce s),e,sub_self]))
      rw [map_sub_test ℓ,sub_eq_zero] at t
      exact t
    · intro L hL
      apply LinearMap.ext
      intro p
      rw [LinearMap.comp_apply,hL,LinearMap.comp_apply,e]
  · rintro ⟨L,hL,_⟩ p hp
    rw [hL,LinearMap.comp_apply,(J_kernel s).mp hp,map_zero]

theorem of_descends {ℓ : State u Λ} (hn : Normal s ℓ) (hd : Descends s ℓ) :
    ℓ = ℓ (start _) • point s := by
  obtain ⟨L,e,_⟩ := (descends_iff s ℓ).mp hd
  have h : HalfFock.NormalSolution L := by
    intro N p
    obtain ⟨x,rfl⟩ := reduce_onto s p
    rw [← normal_image,← LinearMap.comp_apply,← e]
    exact hn N x
  apply LinearMap.ext
  intro p
  rw [e,LinearMap.comp_apply,LinearMap.smul_apply,point,LinearMap.comp_apply,
    LinearMap.comp_apply,reduce_unit]
  exact LinearMap.congr_fun (HalfFock.solution_eq h) _

theorem factors_iff (ℓ : State u Λ) :
    Joint s ℓ ∧ Descends s ℓ ↔ ∃ c : ℂ, ℓ = c • point s := by
  refine ⟨fun h => ⟨_,of_descends s h.1.1 h.2⟩,?_⟩
  rintro ⟨c,rfl⟩
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro N p
    rw [LinearMap.smul_apply,(point_joint s).1 N p,smul_zero]
  · intro X p
    rw [LinearMap.smul_apply,(point_joint s).2.1 X p,smul_zero]
  · intro N M p
    rw [LinearMap.smul_apply,(point_joint s).2.2 N M p,smul_zero]
  · intro p hp
    rw [LinearMap.smul_apply,point_descends s p hp,smul_zero]

theorem weak_zero {N : R} (hN : N ≠ 0) {v : HalfFock.Space}
    (h : ∀ p, ⟪v,Jmap s (normalOp s N p)⟫_ℂ = 0) : v = 0 := by
  apply HalfFock.weak_zero hN
  intro p
  obtain ⟨q,rfl⟩ := reduce_onto s p
  rw [← normal_image]
  exact h q

theorem point_graph : DenseRange (fun p => (Jmap s p,point s p)) := by
  intro x
  refine closure_mono ?_ (HalfFock.origin_graph_dense x)
  rintro _ ⟨p,rfl⟩
  obtain ⟨q,rfl⟩ := reduce_onto s p
  exact ⟨q,rfl⟩

theorem point_unbounded (c : ℝ) :
    ∃ p : Tests u Λ, point s p = 1 ∧ c*‖Jmap s p‖ < 1 := by
  obtain ⟨q,hq,he⟩ := HalfFock.origin_unbounded c
  obtain ⟨p,rfl⟩ := reduce_onto s q
  exact ⟨p,hq,he⟩

def rig (p : Tests u Λ) : State u Λ := conj (point s p) • point s

theorem rig_apply (p q : Tests u Λ) : rig s p q = conj (point s p) * point s q := rfl

theorem rig_unique_of_descends (G : Tests u Λ → State u Λ)
    (hs : ∀ p q, conj (G p q) = G q p) (hu : G (start _) (start _) = 1)
    (hn : ∀ p, Normal s (G p)) (hd : ∀ p, Descends s (G p)) : G = rig s := by
  have e := of_descends s (hn (start _)) (hd (start _))
  rw [hu,one_smul] at e
  funext p
  rw [of_descends s (hn p) (hd p),← hs (start _) p,e]
  rfl

#print axioms point_one
#print axioms point_positive
#print axioms point_joint
#print axioms point_descends
#print axioms descends_iff
#print axioms of_descends
#print axioms factors_iff
#print axioms weak_zero
#print axioms point_graph
#print axioms point_unbounded
#print axioms rig_unique_of_descends
end ADM.Quantum.Half.Dual
