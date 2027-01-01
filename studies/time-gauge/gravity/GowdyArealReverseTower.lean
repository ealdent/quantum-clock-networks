import GowdyArealReverseBase
import GowdyPhysicalRestricted

/-! # Conjugation in the product-vacuum position representation

The countable product realization allows one complex conjugation on
the full Hilbert space. On each word it acts on every occupied site.
The underlying spatial rotations are real changes of variables. -/

noncomputable section
namespace ADM.Gowdy.ArealReverse
open Weyl UV MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 2400

open Product Physical Position₂

/-- Time reversal acts by position-space conjugation on the whole tower. -/
def J : Sector ≃ₗᵢ⋆[ℂ] Sector :=
  (realization.trans C).trans realization.symm

theorem observe_J (x : Sector) : observe (J x) = C (observe x) :=
  realization.apply_symm_apply _

theorem J_ae (x : Sector) :
    ⇑(observe (J x)) =ᵐ[base] fun p => star (observe x p) := by
  rw [observe_J]
  exact C_ae _

theorem J_J (x : Sector) : J (J x) = x := by
  apply observe.injective
  rw [observe_J,observe_J,C_C]

theorem J_inner (x y : Sector) : ⟪J x,J y⟫_ℂ = ⟪y,x⟫_ℂ := by
  rw [← observe.inner_map_map (J x),← observe.inner_map_map y,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [J_ae x,J_ae y] with p hx hy
  simp only [hx,hy,RCLike.inner_apply',Complex.star_def,starRingEnd_self_apply]
  ring

def reverseWord (w : Word Position₂.h) : Word Position₂.h :=
  ⟨fun i => C (w.val i),level w,by
    intro i hi
    dsimp only
    rw [after_level w i hi]
    exact C_vacuum₂⟩

theorem J_ket (w : Word Position₂.h) : J (ket w) = ket (reverseWord w) := by
  let s := Finset.range (level w)
  have hw (i : ℕ) (hi : i ∉ s) : w.val i = vacuum₂ :=
    after_level w i (le_of_not_gt (fun h => hi (Finset.mem_range.mpr h)))
  have hg (i : ℕ) (hi : i ∉ s) : (reverseWord w).val i = vacuum₂ := by
    simp only [reverseWord,hw i hi,C_vacuum₂]
  have hv : ∀ᵐ p ∂volume.prod volume, star (vacuum₂ p) = vacuum₂ p := by
    have h := C_ae vacuum₂
    rw [C_vacuum₂] at h
    exact h.symm
  have hp : ∀ᵐ p ∂base, ∀ i, (reverseWord w).val i (p i) = star (w.val i (p i)) :=
    ae_all_iff.mpr fun i => paired.coordinate_ae i (paired.vacuum_ac.ae_le (C_ae (w.val i)))
  have hq : ∀ᵐ p ∂base, ∀ i, star (vacuum₂ (p i)) = vacuum₂ (p i) :=
    ae_all_iff.mpr fun i => paired.coordinate_ae i (paired.vacuum_ac.ae_le hv)
  apply observe.injective
  apply Lp.ext
  filter_upwards [J_ae (ket w),observe_ket_ae _ s hw,observe_ket_ae _ s hg,hp,hq]
    with p h₁ h₂ h₃ hp' hq'
  rw [h₁,h₂,h₃,Complex.star_def,map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  change star (w.val i (p i) / vacuum₂ (p i)) = _
  rw [star_div₀,hp',hq']

theorem J_vacuum : J vacuumKet = vacuumKet := by
  rw [vacuumKet,J_ket]
  apply congrArg ket
  exact Subtype.ext (funext fun _ => C_vacuum₂)

theorem J_local (i : ℕ) (z : Label) (x : Sector) :
    J (Local i z x) = Local i (flip z) (J x) := by
  refine Product.induction (P := fun u => J (Local i z u) = Local i (flip z) (J u)) x
    (isClosed_eq (J.continuous.comp (Local i z).continuous)
      ((Local i (flip z)).continuous.comp J.continuous)) ?_ (by simp) ?_ ?_
  · intro w
    rw [Local,Local,site_ket,J_ket,J_ket,site_ket]
    apply congrArg ket
    apply Subtype.ext
    funext n
    by_cases hn : n = i <;> simp [reverseWord,change_apply,hn,C_W₂]
  · intro a b ha hb
    simp only [map_add,ha,hb]
  intro c a ha
  rw [map_smul,map_smulₛₗ,map_smulₛₗ,map_smul,ha]

theorem J_rotate (θ : ℕ → ℝ) (x : Sector) :
    J (rotate θ x) = rotate θ (J x) := by
  have hr (u : Sector) : ⇑(observe (rotate θ u)) =ᵐ[base]
      fun p => observe u (turn (-θ) p) := rotation_ae θ (rotation_restricted θ) u
  apply observe.injective
  apply Lp.ext
  filter_upwards [J_ae (rotate θ x),hr x,hr (J x),
    (turn_preserving (-θ)).quasiMeasurePreserving.ae_eq_comp (J_ae x)]
    with p h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃]
  exact h₄.symm

theorem J_shift (δ : ℝ) (x : Sector) : J (shift δ x) = shift δ (J x) :=
  J_rotate (angles δ) x

theorem J_fixed (x : fixed) : J x.val ∈ fixed := by
  intro δ
  rw [← J_shift,x.property δ]

def J₀ : fixed ≃ₗᵢ⋆[ℂ] fixed where
  toFun x := ⟨J x.val,J_fixed x⟩
  invFun x := ⟨J x.val,J_fixed x⟩
  map_add' x y := Subtype.ext (map_add J x.val y.val)
  map_smul' c x := Subtype.ext (map_smulₛₗ J c x.val)
  norm_map' x := J.norm_map x.val
  left_inv x := Subtype.ext (J_J x.val)
  right_inv x := Subtype.ext (J_J x.val)

theorem J₀_val (x : fixed) : (J₀ x).val = J x.val := rfl

theorem J₀_J₀ (x : fixed) : J₀ (J₀ x) = x := Subtype.ext (J_J x.val)

theorem J₀_vacuum : J₀ Physical.vacuum = Physical.vacuum := Subtype.ext J_vacuum

#print axioms J
#print axioms observe_J
#print axioms J_ae
#print axioms J_J
#print axioms J_inner
#print axioms reverseWord
#print axioms J_ket
#print axioms J_vacuum
#print axioms J_local
#print axioms J_rotate
#print axioms J_shift
#print axioms J_fixed
#print axioms J₀
#print axioms J₀_val
#print axioms J₀_J₀
#print axioms J₀_vacuum

end ADM.Gowdy.ArealReverse
