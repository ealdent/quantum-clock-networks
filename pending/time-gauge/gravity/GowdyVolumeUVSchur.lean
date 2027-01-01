import GowdyVolumeUVSchurBase

/-! # Scalar commutant and uniqueness up to one common phase

The scalar is given by a vacuum matrix element. In the intertwining
form, one implementer may be any bounded linear map, so the result
also applies to bounded matrix elements of a larger operator. -/
noncomputable section
namespace ADM.Gowdy.VolumeUVSchur
open Filter Set Product
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem scalar_mirrors (h : Vacuum H) (A : Space h →L[ℂ] Space h)
    (hc : ∀ (i : ℕ) (v : H) x, A (site h i (mirror v) x) = site h i (mirror v) (A x))
    (x : Space h) :
    A x = ⟪ket (reference h),A (ket (reference h))⟫_ℂ • x := by
  let Ω := ket (reference h)
  let z := ⟪Ω,A Ω⟫_ℂ
  have hf (i : ℕ) : site h i (mirror h.val) (A Ω) = A Ω := by
    rw [← hc,mirror_fixes]
  have he : A Ω = z • Ω := fixed_line _ hf
  let B : Space h →L[ℂ] Space h := A - z • ContinuousLinearMap.id ℂ (Space h)
  have hb (y : Space h) : B y = A y - z • y := rfl
  have hm (i : ℕ) (v : H) (y : Space h) :
      B (site h i (mirror v) y) = site h i (mirror v) (B y) := by
    rw [hb,hb,map_sub,map_smul,hc]
  have hz : B Ω = 0 := by rw [hb,he,sub_self]
  exact sub_eq_zero.mp ((hb x).symm.trans (orbit_zero B hm hz x))

theorem scalar_formula (h : Vacuum H) (A : Space h →L[ℂ] Space h)
    (hc : ∀ i (W : Op H) x, A (site h i W x) = site h i W (A x))
    (x : Space h) :
    A x = ⟪ket (reference h),A (ket (reference h))⟫_ℂ • x :=
  scalar_mirrors h A (fun i v => hc i (mirror v)) x

theorem scalar (h : Vacuum H) (A : Space h →L[ℂ] Space h)
    (hc : ∀ i (W : Op H) x, A (site h i W x) = site h i W (A x)) :
    ∃ z : ℂ, ∀ x, A x = z • x :=
  ⟨_,scalar_formula h A hc⟩

variable {h : Vacuum H} {U : ℕ → Op H} {R T : Op (Space h)}

/-- The same proof applies to any two intertwiners of the site
reflections if the second intertwiner is unitary. -/
theorem relative (A : Space h →L[ℂ] Space h) (T : Op (Space h))
    (hc : ∀ (i : ℕ) (v : H), ∃ W : Op H,
      (∀ x, A (site h i (mirror v) x) = site h i W (A x)) ∧
      (∀ x, T (site h i (mirror v) x) = site h i W (T x))) (x : Space h) :
    A x = ⟪T (ket (reference h)),A (ket (reference h))⟫_ℂ • T x := by
  let B := T.symm.toLinearIsometry.toContinuousLinearMap.comp A
  have hb (y : Space h) : T (B y) = A y := T.apply_symm_apply _
  have hm (i : ℕ) (v : H) (y : Space h) :
      B (site h i (mirror v) y) = site h i (mirror v) (B y) := by
    obtain ⟨W,ha,ht⟩ := hc i v
    apply T.injective
    rw [hb,ha,ht,hb]
  have he := congrArg T (scalar_mirrors h B hm x)
  rw [hb,map_smul,← T.inner_map_map,hb] at he
  exact he

/-- Bounded linear intertwiners of all one-site conjugations. -/
theorem intertwiner (A : Space h →L[ℂ] Space h) (hT : Implements h U T)
    (hA : ∀ i (W W' : Op H), (∀ v, U i (W v) = W' (U i v)) →
      ∀ x, A (site h i W x) = site h i W' (A x)) (x : Space h) :
    A x = ⟪T (ket (reference h)),A (ket (reference h))⟫_ℂ • T x := by
  refine relative A T (fun i v => ?_) x
  let W := ((U i).symm.trans (mirror v)).trans (U i)
  have he (y : H) : U i (mirror v y) = W (U i y) := by
    simp only [W,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
  exact ⟨W,hA i _ _ he,hT i _ _ he⟩

theorem phase_formula (hR : Implements h U R) (hT : Implements h U T) (x : Space h) :
    R x = ⟪T (ket (reference h)),R (ket (reference h))⟫_ℂ • T x :=
  intertwiner R.toLinearIsometry.toContinuousLinearMap hT hR x

theorem phase (hR : Implements h U R) (hT : Implements h U T) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, R x = z • T x := by
  refine ⟨_,?_,phase_formula hR hT⟩
  have e := congrArg norm (phase_formula hR hT (ket (reference h)))
  rw [R.norm_map,norm_smul,T.norm_map,reference_norm,mul_one] at e
  exact e.symm

#print axioms scalar_mirrors
#print axioms scalar_formula
#print axioms scalar
#print axioms relative
#print axioms intertwiner
#print axioms phase_formula
#print axioms phase

end ADM.Gowdy.VolumeUVSchur
