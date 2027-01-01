import SplitMixedBase

/-! # Preserving all axial vacua would kill transport of every axial momentum -/
noncomputable section
namespace ADM.Split.MixTest
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat Transport
open Dispersion (Axial)
open AxialData
variable {n : ℕ} {L B : Stencil n} {a : Cell n → ℝ}

def level (a : Cell n → ℝ) (r : ℝ) (x : Cell n) : ℝ := if a x = r then 1 else 0

theorem level_sq (a : Cell n → ℝ) (r : ℝ) :
    level a r * level a r = level a r := by
  funext x
  simp only [Pi.mul_apply,level]
  split <;> simp

theorem level_axial (ha : Axial a) (r : ℝ) : Axial (level a r) := by
  intro x y hx
  simp only [level,ha x y hx]

theorem levels (a : Cell n → ℝ) : (∑ r ∈ univ.image a, r • level a r) = a := by
  classical
  funext x
  have h : a x ∈ univ.image a := mem_image.mpr ⟨x,mem_univ _,rfl⟩
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,level,mul_ite,
    mul_zero,mul_one,sum_ite_eq,h,↓reduceIte]

theorem detect (h : B a ≠ 0) : ∃ r : ℝ, defect B (level a r) ≠ 0 := by
  by_contra! he
  apply h
  rw [←levels a,map_sum]
  exact sum_eq_zero fun r _ => by rw [map_smul, (idempotent B (level_sq a r)).mp (he r), smul_zero]

def silent (B : Stencil n) := ∀ a : Cell n → ℝ, Axial a → B a = 0

theorem rigid (B : Stencil n) :
    (∀ a : Cell n → ℝ, Axial a → defect B a = 0) ↔ silent B := by
  constructor
  · intro h a ha
    by_contra hx
    obtain ⟨r,hr⟩ := detect hx
    exact hr (h _ (level_axial ha r))
  · intro h a ha
    have he : Axial (a * a) := fun x y e => by simp only [Pi.mul_apply,ha x y e]
    rw [defect,h _ he,h _ ha,mul_zero,smul_zero,sub_self]

theorem preserve_iff (h : Dual L B) :
    (∀ a : Cell n → ℝ, Axial a → ∀ f : R,
       poisson (generator L) ((normal f).grid n) (data 1 a 0 1) = 0) ↔ silent B := by
  rw [←rigid]
  constructor
  · intro he a ha
    exact (self B a).mp ((centered h _ _).symm.trans (he _ ha _))
  · intro he a ha f
    rw [centered h,he a ha,mul_zero,map_zero,mul_zero]

theorem preserve_edge_iff (h : Dual L B) :
    (∀ a : Cell n → ℝ, Axial a → ∀ f : R,
       poisson (generator L) ((Laplace.normalEdge f).grid n) (data 1 a 0 1) = 0) ↔
         silent B := by
  simp only [← preserve_iff h,centered h,edge h]

theorem no_transport (h : Dual L B) (ha : Axial a) (hB : B a ≠ 0) :
    ∃ u : Cell n → ℝ, Axial u ∧ u*u = u ∧
      OnGrid (data 1 u 0 1) ∧ generator L (data 1 u 0 1) = 0 ∧
      ∃ f : R, poisson (generator L) ((normal f).grid n) (data 1 u 0 1) ≠ 0 ∧
        poisson (generator L) ((Laplace.normalEdge f).grid n) (data 1 u 0 1) ≠ 0 := by
  obtain ⟨r,hr⟩ := detect hB
  exact ⟨_,level_axial ha r,level_sq a r,select h (level_axial ha r) hr⟩

#print axioms level_sq
#print axioms levels
#print axioms detect
#print axioms rigid
#print axioms preserve_iff
#print axioms preserve_edge_iff
#print axioms no_transport

end ADM.Split.MixTest
