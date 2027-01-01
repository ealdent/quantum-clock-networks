import TorusAntiWickCylinder
import TorusOsgoodEstimate

/-! # Orthogonal decomposition according to every spectator occupation -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
open AntiWick.Infinite (analyze law plane density coeff mode)
open Bargmann (mono)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 650000
variable {κ : Type}

variable {ι : Type} {e : ι ↪ κ}


abbrev Tail (e : ι ↪ κ) := {a : Multiset κ // ∀ i, e i ∉ a}

def combine (e : ι ↪ κ) (p : Tail e × Multiset ι) : Multiset κ :=
  p.2.map e + p.1.val

theorem combine_bijective (e : ι ↪ κ) : Function.Bijective (combine e) := by
  classical
  constructor
  · rintro ⟨a,μ⟩ ⟨b,ν⟩ he
    have h : μ = ν := by
      apply Multiset.ext.mpr
      intro i
      have q := congrArg (Multiset.count (e i)) he
      simpa only [combine,Multiset.count_add,Multiset.count_map_eq_count' e _ e.injective,
        Multiset.count_eq_zero_of_notMem (a.property i),
        Multiset.count_eq_zero_of_notMem (b.property i),add_zero] using q
    subst ν
    exact Prod.ext (Subtype.ext (add_left_cancel he)) rfl
  · intro μ
    obtain ⟨m,a,h,ha⟩ := AntiWick.Infinite.split_occupation e μ
    exact ⟨(⟨a,ha⟩,m),h⟩

def assemble (e : ι ↪ κ) : Tail e × Multiset ι ≃ Multiset κ :=
  Equiv.ofBijective (combine e) (combine_bijective e)

theorem fill_orthonormal (a : Tail e) :
    Orthonormal ℂ (fun μ : Multiset ι => basis κ (μ.map e + a.val)) := by
  classical
  rw [orthonormal_iff_ite]
  intro μ ν
  rw [orthonormal_iff_ite.mp (basis κ).orthonormal]
  simp only [add_left_inj,(Multiset.map_injective e.injective).eq_iff]

def fill (a : Tail e) : Fock ι →ₗᵢ[ℂ] Fock κ :=
  (fill_orthonormal a).orthogonalFamily.linearIsometry

theorem fill_basis (a : Tail e) (μ : Multiset ι) :
    fill a (basis ι μ) = basis κ (μ.map e + a.val) := by
  classical
  have h : basis ι μ = lp.single 2 μ (1:ℂ) := (basis ι).repr_self μ
  rw [h,fill,OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply,one_smul]

def slice (a : Tail e) : Fock κ →L[ℂ] Fock ι := (fill a).toContinuousLinearMap.adjoint

theorem slice_entry (a : Tail e) (μ : Multiset ι) (y : Fock κ) :
    ⟪basis ι μ,slice a y⟫_ℂ = ⟪basis κ (μ.map e + a.val),y⟫_ℂ := by
  rw [slice,ContinuousLinearMap.adjoint_inner_right,← fill_basis]
  rfl

theorem slice_basis [DecidableEq κ] (a b : Tail e) (ν : Multiset ι) :
    slice a (basis κ (ν.map e + b.val)) = if a = b then basis ι ν else 0 := by
  classical
  apply (basis ι).repr.injective
  apply lp.ext
  funext μ
  rw [HilbertBasis.repr_apply_apply,slice_entry]
  have he : μ.map e + a.val = ν.map e + b.val ↔ (a = b ∧ μ = ν) :=
    by
      change assemble e (a,μ) = assemble e (b,ν) ↔ _
      rw [(assemble e).injective.eq_iff,Prod.mk.injEq]
  rw [orthonormal_iff_ite.mp (basis κ).orthonormal]
  simp only [he]
  by_cases h : a = b
  · rw [if_pos h,HilbertBasis.repr_apply_apply,orthonormal_iff_ite.mp (basis ι).orthonormal]
    simp [h]
  · simp [h]

theorem slice_sum (e : ι ↪ κ) (x y : Fock κ) :
    HasSum (fun a : Tail e => ⟪slice a x,slice a y⟫_ℂ) ⟪x,y⟫_ℂ := by
  have hs {σ : Type} (x y : Fock σ) : HasSum
      (fun μ => ⟪⟪basis σ μ,x⟫_ℂ,⟪basis σ μ,y⟫_ℂ⟫_ℂ) ⟪x,y⟫_ℂ := by
    simpa only [LinearIsometryEquiv.inner_map_map,HilbertBasis.repr_apply_apply] using
      lp.hasSum_inner (𝕜:=ℂ) ((basis σ).repr x) ((basis σ).repr y)
  apply ((assemble e).hasSum_iff.mpr (hs x y)).prod_fiberwise
  intro a
  refine (hs (slice a x) (slice a y)).congr_fun fun μ => ?_
  rw [slice_entry,slice_entry]
  rfl

#print axioms slice_basis
#print axioms slice_sum
end ADM.Quantum.Osgood
