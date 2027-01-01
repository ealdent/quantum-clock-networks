import VolumeDensity

/-! Signed determinant deformation in density two, with constants
absorbed into a real coefficient. All three brackets remain valid on
the common polynomial domain, including the full-rank flux sectors. -/
noncomputable section
open FieldTest

namespace FieldTest
variable {X : Type} [AddCommGroup X] [Module ℝ X]

def withTerm (k : ℝ) (P : Expr X X) (V : Expr X ℂ) : Module.End ℂ (Wave X) :=
  momentum P + (k:ℂ) • multiplier V

theorem withTerm_apply (k : ℝ) (P : Expr X X) (V : Expr X ℂ) (p : Wave X) (e : X) :
    (withTerm k P V p).val e = (momentum P p).val e + k * (V.ev e * p.val e) := rfl

theorem withTerm_comm (k : ℝ) (P Q : Expr X X) (V W : Expr X ℂ) (p : Wave X) (e : X) :
    (withTerm k P V (withTerm k Q W p)).val e - (withTerm k Q W (withTerm k P V p)).val e =
      (momentum P (momentum Q p)).val e - (momentum Q (momentum P p)).val e +
      Complex.I * k * ((Q.along V).ev e - (P.along W).ev e) * p.val e := by
  have h := multiplier_comm P W p e
  have j := multiplier_comm Q V p e
  simp only [mult_val] at h j
  simp only [withTerm, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mult_val]
  linear_combination (k:ℂ) * h - (k:ℂ) * j

theorem withTerm_zero (k : ℝ) (P : Expr X X) :
    withTerm k P (.const 0) = momentum P := by
  refine LinearMap.ext fun p => Subtype.ext (funext fun e => ?_)
  rw [withTerm_apply, Expr.ev_const, zero_mul, mul_zero, add_zero]

end FieldTest

namespace Electric.Chart.Integral
variable {R : Type} [CommRing R] [Algebra ℝ R] {C : Chart (Fin 3) R}
  (L : C.Integral) (k : ℝ)

def H (f : R) : Module.End ℂ (Wave C.Triad) :=
  withTerm k (C.normal f) (L.potentialTerm f)

theorem H_at (f : R) (p : Wave C.Triad) (e : C.Triad) :
    (L.H k f p).val e = -Complex.I * (act (C.normal f) p).val e +
      k * ((L.rate f e : ℂ) * p.val e) := rfl

theorem full_brackets (X Y : Vec R) (f g : R) (p : Wave C.Triad) (e : C.Triad) :
    ((momentum (C.spatial X) (momentum (C.spatial Y) p)).val e -
      (momentum (C.spatial Y) (momentum (C.spatial X) p)).val e =
        Complex.I * (momentum (C.spatial (C.br X Y)) p).val e) ∧
    ((momentum (C.spatial X) (L.H k f p)).val e -
      (L.H k f (momentum (C.spatial X) p)).val e =
        Complex.I * (L.H k (C.lapse X f) p).val e) ∧
    ((L.H k f (L.H k g p)).val e - (L.H k g (L.H k f p)).val e =
        Complex.I * (momentum (C.spatial (C.shift f g e)) p).val e) := by
  obtain ⟨hDD,hDH,hHH⟩ := C.algebra X Y f g e p
  refine ⟨hDD,?_,?_⟩
  · have h := withTerm_comm k (C.spatial X) (C.normal f) (.const 0) (L.potentialTerm f) p e
    rw [withTerm_zero, Expr.along_const, Expr.ev_const, L.potential_spatial, hDH] at h
    unfold H
    rw [h, withTerm_apply]
    ring
  · unfold H
    rw [withTerm_comm, hHH, L.potential_normal]
    simp

#print axioms FieldTest.withTerm_comm
#print axioms H_at
#print axioms full_brackets
end Electric.Chart.Integral
