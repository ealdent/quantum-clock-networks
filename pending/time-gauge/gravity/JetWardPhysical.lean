import JetWardOrigin
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Exact joint coinvariants of the seed-cyclic domain -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ Half
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1020000

variable (u : Interaction) (Λ : ℝ)

theorem cyclic_induction (P : Cyclic u Λ → Prop)
    (h0 : P 0) (hadd : ∀ p q, P p → P q → P (p+q))
    (hsmul : ∀ c : ℂ, ∀ p, P p → P (c • p))
    (hword : ∀ xs, P (cyclicWord u Λ xs)) (p : Cyclic u Λ) : P p := by
  obtain ⟨p,hp⟩ := p
  unfold cyclic at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨xs,rfl⟩ := hp
    exact hword xs
  | zero => exact h0
  | add p q _ _ ih ik => exact hadd _ _ ih ik
  | smul r p _ ih => exact hsmul _ _ ih

theorem cyclic_span : Submodule.span ℂ (Set.range (cyclicWord u Λ)) = ⊤ := by
  apply eq_top_iff.mpr
  intro p _
  refine cyclic_induction u Λ _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    (fun c _ => Submodule.smul_mem _ c) ?_ p
  exact fun xs => Submodule.subset_span ⟨xs,rfl⟩

def normalSpan : Submodule ℂ (Cyclic u Λ) :=
  Submodule.span ℂ {q | ∃ N p, Hcyc u Λ N p = q}

theorem residual_mem (p : Cyclic u Λ) :
    p - amplitude u Λ p • cyclicUnit u Λ ∈ normalSpan u Λ := by
  induction p using cyclic_induction u Λ with
  | h0 => erw [map_zero,zero_smul,sub_zero (0 : Cyclic u Λ)]; exact Submodule.zero_mem _
  | hadd p q ih ik =>
    erw [map_add,add_smul,add_sub_add_comm p q (amplitude u Λ p • cyclicUnit u Λ) (amplitude u Λ q • cyclicUnit u Λ)]
    exact Submodule.add_mem _ ih ik
  | hsmul c p ih =>
    erw [map_smul,smul_eq_mul,← smul_smul,← smul_sub c p (amplitude u Λ p • cyclicUnit u Λ)]
    exact Submodule.smul_mem _ c ih
  | hword xs =>
    cases xs with
    | nil =>
      erw [cyclicWord_nil,amplitude_unit,one_smul,sub_self (cyclicUnit u Λ)]
      exact Submodule.zero_mem _
    | cons N xs =>
      erw [cyclicWord_cons,amplitude_normal,zero_smul,sub_zero (Hcyc u Λ N (cyclicWord u Λ xs))]
      exact Submodule.subset_span ⟨_,_,rfl⟩

theorem normalSpan_eq : normalSpan u Λ = LinearMap.ker (amplitude u Λ) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨N,p,rfl⟩
    exact amplitude_normal u Λ N p
  · intro p hp
    change amplitude u Λ p = 0 at hp
    have h := residual_mem u Λ p
    erw [hp,zero_smul,sub_zero p] at h
    exact h

theorem amplitude_spatial (X : Vec R) (p : Cyclic u Λ) :
    amplitude u Λ (Dcyc u Λ X p) = 0 := by
  induction p using cyclic_induction u Λ with
  | h0 => rw [map_zero,map_zero]
  | hadd p q ih ik => rw [map_add,map_add,ih,ik,zero_add]
  | hsmul c p ih => rw [map_smul,map_smul,ih,smul_zero]
  | hword xs =>
    cases xs with
    | nil =>
      have e : Dcyc u Λ X (cyclicWord u Λ []) = 0 := Subtype.ext (D_seed X)
      rw [e,map_zero]
    | cons N xs =>
      let q := cyclicWord u Λ xs
      have e : Dcyc u Λ X (Hcyc u Λ N q) =
          Complex.I • Hcyc u Λ (chart.dir X N + (1/2:ℝ) • (chart.div X * N)) q +
          Hcyc u Λ N (Dcyc u Λ X q) := by
        apply Subtype.ext
        have h := LinearMap.congr_fun (half_DH u Λ N X) q.val
        rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
          LinearMap.smul_apply,sub_eq_iff_eq_add] at h
        exact h
      rw [cyclicWord_cons,e,map_add,map_smul,amplitude_normal,amplitude_normal,smul_zero,zero_add]

theorem amplitude_structure (N M : R) (p : Cyclic u Λ) :
    amplitude u Λ (Scyc u Λ N M p) = 0 := by
  have e : Scyc u Λ N M p = (-Complex.I) •
      (Hcyc u Λ N (Hcyc u Λ M p) - Hcyc u Λ M (Hcyc u Λ N p)) :=
    Subtype.ext (structure_eq u Λ N M p.val)
  erw [e,map_smul,map_sub (amplitude u Λ) (Hcyc u Λ N (Hcyc u Λ M p)) (Hcyc u Λ M (Hcyc u Λ N p)),amplitude_normal,amplitude_normal,sub_self,smul_zero]

/-- The universal property also applies to solution maps into vector spaces. -/
theorem factor_amplitude {E : Type*} [AddCommGroup E] [Module ℂ E]
    (J : Cyclic u Λ →ₗ[ℂ] E) (hn : ∀ N p, J (Hcyc u Λ N p) = 0) (p : Cyclic u Λ) :
    J p = amplitude u Λ p • J (cyclicUnit u Λ) := by
  have h : normalSpan u Λ ≤ LinearMap.ker J := by
    apply Submodule.span_le.mpr
    rintro _ ⟨N,q,rfl⟩
    exact hn _ _
  have e := LinearMap.mem_ker.mp (h (residual_mem u Λ p))
  erw [map_sub J p (amplitude u Λ p • cyclicUnit u Λ),map_smul,sub_eq_zero] at e
  exact e

theorem solution_iff (ℓ : Cyclic u Λ →ₗ[ℂ] ℂ) :
    (∀ N p, ℓ (Hcyc u Λ N p) = 0) ↔ ℓ = ℓ (cyclicUnit u Λ) • amplitude u Λ := by
  constructor
  · intro h
    ext p
    rw [LinearMap.smul_apply,smul_eq_mul,mul_comm]
    exact factor_amplitude u Λ ℓ h p
  · intro h N p
    conv => lhs; rw [h]
    rw [LinearMap.smul_apply,amplitude_normal,smul_zero]

theorem amplitude_onto : Function.Surjective (amplitude u Λ) := by
  intro c
  exact ⟨c • cyclicUnit u Λ,by rw [map_smul,amplitude_unit,smul_eq_mul,mul_one]⟩

def physicalLine :=
  (Submodule.quotEquivOfEq _ _ (normalSpan_eq u Λ)).trans
    (LinearMap.quotKerEquivOfSurjective (M := Cyclic u Λ) (R := ℂ) (M₂ := ℂ)
      (amplitude u Λ) (amplitude_onto u Λ))

theorem physicalLine_mk (p : Cyclic u Λ) :
    physicalLine u Λ (Submodule.Quotient.mk p) = amplitude u Λ p := rfl

#print axioms cyclic_span
#print axioms normalSpan_eq
#print axioms amplitude_spatial
#print axioms amplitude_structure
#print axioms factor_amplitude
#print axioms solution_iff
#print axioms physicalLine_mk
end ADM.Quantum.JetWard
