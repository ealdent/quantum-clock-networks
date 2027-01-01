import TorusOsgoodHermite
import TorusGaussianSums

/-! # Orthogonality and matrix coefficients of the two occupation labels -/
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

open AntiWick.Infinite (factorials)
variable [Fintype κ] [DecidableEq κ]

abbrev Gaussian (κ : Type) := Lp ℂ 2 (law κ)


def gaussKet (r : Row κ) : Gaussian κ := (hermite_pol r.1 r.2).vec

theorem gaussKet_ae (r : Row κ) : ∀ᵐ z ∂law κ, gaussKet r z = hermite r.1 r.2 z :=
  (hermite_pol _ _).ae

theorem gaussKet_empty (ν : Multiset κ) : gaussKet (0,ν) = mode ν := by
  apply Lp.ext
  filter_upwards [gaussKet_ae (0,ν),AntiWick.Infinite.mode_ae ν] with z h k
  rw [h,k,hermite_zero]

def amplitude (r : Row κ) (g : CF κ) :=
  ∫ z, conj (hermite r.1 r.2 z) * g z ∂law κ

theorem amplitude_inner (r : Row κ) (w : Gaussian κ) {g : CF κ}
    (hg : ∀ᵐ z ∂law κ, w z = g z) :
    ⟪gaussKet r,w⟫_ℂ = amplitude r g := by
  rw [L2.inner_def,amplitude]
  refine integral_congr_ae ?_
  filter_upwards [gaussKet_ae r,hg] with z h k
  rw [h,k,RCLike.inner_apply']

theorem lowering (i : κ) (r : Row κ) {g : CF κ} (hg : First g) :
    amplitude r (annihilate i g) = (step i r.1:ℂ) * amplitude (bump i r) g := by
  unfold amplitude bump
  rw [← gaussian_adjoint i (hermite_pol _ _) hg,hermite_up,← integral_const_mul]
  simp only [map_mul,Complex.conj_ofReal,mul_assoc]

theorem ortho_step (i : κ) (r s : Row κ) :
    (step i r.1:ℂ) * ⟪gaussKet (bump i r),gaussKet s⟫_ℂ =
      amplitude r (annihilate i (hermite s.1 s.2)) := by
  rw [amplitude_inner _ _ (gaussKet_ae s),lowering _ _ (hermite_pol _ _).first]

theorem ortho_missing (i : κ) (r s : Row κ) (hi : i ∉ s.1) :
    ⟪gaussKet (bump i r),gaussKet s⟫_ℂ = 0 := by
  have hn := Complex.ofReal_ne_zero.mpr (step_pos i r.1).ne'
  apply mul_left_cancel₀ hn
  rw [ortho_step,ann_hermite,Multiset.count_eq_zero_of_notMem hi]
  simp [amplitude]

theorem gaussian_orthonormal : Orthonormal ℂ (gaussKet (κ:=κ)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨μ,ν⟩ ⟨ρ,σ⟩
  induction μ using Multiset.induction_on generalizing ρ with
  | empty =>
    induction ρ using Multiset.induction_on with
    | empty =>
      rw [gaussKet_empty,gaussKet_empty]
      simpa using (orthonormal_iff_ite.mp
        (AntiWick.Infinite.modes_orthonormal κ) ν σ)
    | cons i ρ _ =>
      have h := ortho_missing i (ρ,σ) (0,ν) (by simp)
      unfold bump at h
      rw [← inner_conj_symm,h,map_zero]
      simp
  | cons i μ ih =>
    by_cases hi : i ∈ ρ
    · obtain ⟨ρ',rfl⟩ : ∃ ρ', ρ = i ::ₘ ρ' := ⟨_,(Multiset.cons_erase hi).symm⟩
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (step_pos i μ).ne')
      have e := ortho_step i (μ,ν) (i ::ₘ ρ',σ)
      change (step i μ:ℂ) * ⟪gaussKet (i ::ₘ μ,ν),gaussKet (i ::ₘ ρ',σ)⟫_ℂ =
        amplitude (μ,ν) (annihilate i (hermite (i ::ₘ ρ') σ)) at e
      rw [e,hermite_down]
      have ht : amplitude (μ,ν) (fun z => (step i ρ':ℂ)*hermite ρ' σ z) =
          (step i ρ':ℂ) * ⟪gaussKet (μ,ν),gaussKet (ρ',σ)⟫_ℂ := by
        rw [amplitude_inner _ _ (gaussKet_ae (ρ',σ)),amplitude,amplitude,← integral_const_mul]
        simp only [mul_left_comm]
      rw [ht,ih]
      by_cases h : μ = ρ' <;> simp [h]
    · have hh : i ::ₘ μ ≠ ρ := by intro h; apply hi; rw [← h]; simp
      rw [if_neg (by intro h; exact hh (congrArg Prod.fst h))]
      exact ortho_missing i (μ,ν) (ρ,σ) hi

#print axioms lowering
#print axioms gaussian_orthonormal
end ADM.Quantum.Osgood
