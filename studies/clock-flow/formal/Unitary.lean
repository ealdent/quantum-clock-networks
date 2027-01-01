import ClockFlow.Resonance
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! The change across a contact is unitary, including singular detunings
and local calibrations for which I + d T is not invertible. -/
noncomputable section
namespace ClockFlow

open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {T : E →ₗ[ℂ] E} {d c : ℂ}

def face (T : E →ₗ[ℂ] E) (d c : ℂ) := LinearMap.id + (d + c) • T

theorem face_apply (x : E) :
    face T d c x = x + d • T x + c • T x := by
  simp [face, add_smul, add_assoc]

theorem face_minus (x : E) :
    face T d (-c) x = x + d • T x - c • T x := by
  rw [face_apply, neg_smul, sub_eq_add_neg]

theorem same_inner (ht : T.IsSymmetric) (hd : star d = d) (hc : star c = -c)
    (x y : E) :
    inner ℂ (face T d c x) (face T d c y) =
    inner ℂ (face T d (-c) x) (face T d (-c) y) := by
  change conj d = d at hd
  change conj c = -c at hc
  simp only [face, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_add,
    map_neg, hd, hc, ht x y]
  ring

theorem face_bijective [FiniteDimensional ℂ E]
    (ht : T.IsSymmetric) (hd : star d = d) (hc : star c = -c) (hn : c ≠ 0) :
    Function.Bijective (face T d c) := by
  suffices inj : Function.Injective (face T d c) from
    ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  suffices zero : ∀ z, face T d c z = 0 → z = 0 by
    intro x y e
    exact sub_eq_zero.mp (zero _ (by rw [map_sub, e, sub_self]))
  intro x hx
  have h := same_inner ht hd hc x x
  rw [hx, inner_zero_left, eq_comm, inner_self_eq_zero] at h
  rw [face_apply] at hx
  rw [face_minus] at h
  have he : (2*c) • T x = 0 := by
    calc
      _ = (x + d • T x + c • T x) - (x + d • T x - c • T x) := by module
      _ = 0 := by rw [hx, h, sub_self]
  have he' := (smul_eq_zero.mp he).resolve_left (mul_ne_zero two_ne_zero hn)
  simpa [he'] using hx

/-- Every input has a unique raw amplitude. The output is obtained by
one unitary on the whole payload space, without an input-dependent weight. -/
theorem unitary_contact [FiniteDimensional ℂ E]
    (ht : T.IsSymmetric) (hd : star d = d) (hc : star c = -c) (hn : c ≠ 0) :
    ∃ U : E ≃ₗᵢ[ℂ] E, ∀ x, U (face T d (-c) x) = face T d c x := by
  let Q := LinearEquiv.ofBijective _ (face_bijective ht hd hc hn)
  let R := LinearEquiv.ofBijective _ (face_bijective ht hd
    (show star (-c) = - -c by rw [star_neg, hc]) (neg_ne_zero.mpr hn))
  let V := R.symm.trans Q
  have e : ∀ x y, inner ℂ (V x) (V y) = inner ℂ x y := by
    intro x y
    obtain ⟨a,rfl⟩ := R.surjective x
    obtain ⟨b,rfl⟩ := R.surjective y
    simp only [V, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact same_inner ht hd hc a b
  refine ⟨V.isometryOfInner e, fun x => ?_⟩
  change Q (R.symm (R x)) = Q x
  rw [LinearEquiv.symm_apply_apply]

end ClockFlow
