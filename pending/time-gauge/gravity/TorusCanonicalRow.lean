import TorusCanonicalBase

/-! # Composition and inversion of the two travelling oscillator rows. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

theorem mix (a b e f : ℂ) (x y : Space) :
    e • (a • x + b • y) + f • (conj a • y + conj b • x) =
    (e*a+f*conj b) • x + (e*b+f*conj a) • y := by
  rw [add_comm (conj a • y),smul_add,smul_add,add_add_add_comm,
    smul_smul,smul_smul,smul_smul,smul_smul,← add_smul,← add_smul]

theorem Row.thenDo (h : Row U i a b) (k : Row V i e f) (hu : Admissible U) :
    Row (U.trans V) i (e*a+f*conj b) (e*b+f*conj a) where
  lower d x hx := by
    rw [LinearIsometryEquiv.trans_apply,k.lower _ _ ((hu.domain _).mpr hx),h.lower _ _ hx,
      h.raise _ _ hx,Bool.not_not,←map_smul,←map_smul,←map_add,mix]
    rfl
  raise d x hx := by
    rw [LinearIsometryEquiv.trans_apply,k.raise _ _ ((hu.domain _).mpr hx),h.raise _ _ hx,
      h.lower _ _ hx,Bool.not_not,←map_smul,←map_smul,←map_add]
    have hm := mix (conj a) (conj b) (conj e) (conj f)
      (fullCreate (.inr (i,d)) x) (fullAnnihilate (.inr (i,!d)) x)
    simp only [starRingEnd_self_apply] at hm
    rw [hm]
    simp only [map_add,map_mul,starRingEnd_self_apply,LinearIsometryEquiv.trans_apply]

theorem undo (g : a*conj a - b*conj b = 1) (x y : Space) :
    conj a • (a • x+b • y) + (-b) • (conj a • y+conj b • x) = x := by
  rw [mix,show conj a * a + -b * conj b = 1 by linear_combination g,
    show conj a * b + -b * conj a = 0 by ring,one_smul,zero_smul,add_zero]

theorem Row.inv (h : Row U i a b) (hu : Admissible U) (g : a*conj a - b*conj b = 1) :
    Row U.symm i (conj a) (-b) where
  lower d x hx := by
    obtain ⟨y,hy,rfl⟩ : ∃ y, regular y ∧ U y = x :=
      ⟨_,(hu.inv.domain _).mpr hx,U.apply_symm_apply _⟩
    rw [LinearIsometryEquiv.symm_apply_apply,h.lower _ _ hy,h.raise _ _ hy,Bool.not_not,
      ←map_smul,←map_smul,←map_add,undo g,LinearIsometryEquiv.symm_apply_apply]
  raise d x hx := by
    obtain ⟨y,hy,rfl⟩ : ∃ y, regular y ∧ U y = x :=
      ⟨_,(hu.inv.domain _).mpr hx,U.apply_symm_apply _⟩
    have g' : conj a*conj (conj a) - conj b*conj (conj b) = 1 := by
      simpa only [map_sub,map_mul,map_one] using congrArg (conj : ℂ → ℂ) g
    have he := undo g' (fullCreate (.inr (i,d)) y) (fullAnnihilate (.inr (i,!d)) y)
    simp only [starRingEnd_self_apply] at he
    rw [LinearIsometryEquiv.symm_apply_apply,h.raise _ _ hy,h.lower _ _ hy,Bool.not_not,
      starRingEnd_self_apply,map_neg,←map_smul,←map_smul,←map_add,he,
      LinearIsometryEquiv.symm_apply_apply]
#print axioms mix
#print axioms Row.thenDo
#print axioms undo
#print axioms Row.inv

end ADM.Quantum.Osgood.Quadratic.Canonical
