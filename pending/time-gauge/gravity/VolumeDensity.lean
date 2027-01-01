import MetricResponse

/-! The determinant multiplier is a polynomial on the common domain.
Its response to two normal deformations is symmetric even in sectors
without a global clock. Its response to a shift is the weight-two
density law. -/
noncomputable section
open FieldTest
namespace Electric

variable {R : Type} [CommRing R] [Algebra ℝ R]

def crossMap : Vec R →ₗ[ℝ] Vec R →ₗ[ℝ] Vec R :=
  LinearMap.mk₂ ℝ cross
    (by intros; funext i; fin_cases i <;> simp [cross] <;> ring)
    (by intros; funext i; fin_cases i <;> simp [cross, Algebra.smul_def] <;> ring)
    (by intros; funext i; fin_cases i <;> simp [cross] <;> ring)
    (by intros; funext i; fin_cases i <;> simp [cross, Algebra.smul_def] <;> ring)

def dotMap : Vec R →ₗ[ℝ] Vec R →ₗ[ℝ] R :=
  LinearMap.mk₂ ℝ dot
    (by intros; simp [dot]; ring) (by intros; simp [dot, Algebra.smul_def]; ring)
    (by intros; simp [dot]; ring) (by intros; simp [dot, Algebra.smul_def]; ring)

namespace Chart
variable (C : Chart (Fin 3) R)
set_option maxHeartbeats 1600000

def determinant : Expr C.Triad R :=
  .bil dotMap (.bil crossMap (.lin C.solenoidal.subtype C.x) (.lin C.solenoidal.subtype C.y))
    (.lin C.solenoidal.subtype C.z)

theorem det_ev (e : C.Triad) : C.determinant.ev e = C.det e := rfl

theorem det_deriv (P : C.Gen) (e : C.Triad) :
    (P.along C.determinant).ev e =
      triple (P.ev e).1.val e.2.1.val e.2.2.val +
      triple (P.ev e).2.1.val e.2.2.val e.1.val +
      triple (P.ev e).2.2.val e.1.val e.2.1.val := by
  simp only [determinant, Expr.along_bil, Expr.ev_add, Expr.ev_bil, map_add,
    LinearMap.add_apply]
  rw [triple_rotate (P.ev e).2.2.val, ← triple_rotate e.1.val (P.ev e).2.1.val]
  rfl

theorem twist_triple (f : R) (E F : C.Flux) :
    triple (C.twist f E F).val E.val F.val = f * triple (C.br E.val F.val) E.val F.val := by
  rw [C.twist_apply]
  simp [triple, dot, cross]
  ring

theorem det_symmetric (e : C.Triad) (f g : R) :
    g * ((C.normal f).along C.determinant).ev e =
    f * ((C.normal g).along C.determinant).ev e := by
  simp only [C.det_deriv, C.normal_ev, C.twist_triple]
  ring

omit [Algebra ℝ R] in
private theorem linear_volume (A : Fin 3 → Vec R) (E F G : Vec R)
    (L : Vec R → Vec R) (hl : ∀ V i, L V i = ∑ j, V j * A j i) :
    triple (L E) F G + triple (L F) G E + triple (L G) E F =
      (∑ i, A i i) * triple E F G := by
  simp [triple, dot, cross, hl, Fin.sum_univ_three]
  ring

private theorem dir_volume (X E F G : Vec R) :
    triple (fun i => C.dir X (E i)) F G +
    triple (fun i => C.dir X (F i)) G E +
    triple (fun i => C.dir X (G i)) E F =
    C.dir X (triple E F G) := by
  simp [triple, dot, cross, dir_mul, dir_add, dir_sub]
  ring

private theorem split_drag (X E F G : Vec R) :
    triple (C.drag X E) F G =
    triple (fun i => C.dir X (E i)) F G - triple (fun i => C.dir E (X i)) F G +
      C.div X * triple E F G := by
  simp [drag, br, triple, dot, cross]
  ring

theorem drag_volume (X E F G : Vec R) :
    triple (C.drag X E) F G + triple (C.drag X F) G E + triple (C.drag X G) E F =
      C.dir X (triple E F G) + 2 * C.div X * triple E F G := by
  have h := linear_volume (fun j i => C.d j (X i)) E F G
    (fun V i => C.dir V (X i)) (fun _ _ => rfl)
  simp only [C.split_drag, ← C.dir_volume X E F G, div,
    ← triple_rotate E F G, ← triple_rotate F G E]
  linear_combination -h

theorem det_spatial (e : C.Triad) (X : Vec R) :
    ((C.spatial X).along C.determinant).ev e = C.dir X (C.det e) + 2 * C.div X * C.det e := by
  rw [C.det_deriv, C.spatial_ev]
  exact C.drag_volume X e.1.val e.2.1.val e.2.2.val

namespace Integral
variable {C} (L : C.Integral)

def potentialTerm (f : R) : Expr C.Triad ℂ :=
  .lin Complex.ofRealCLM.toLinearMap (.lin L.avg (.lin (LinearMap.mul ℝ R f) C.determinant))

theorem potential_ev (f : R) (e : C.Triad) :
    (L.potentialTerm f).ev e = (L.rate f e : ℂ) := rfl

theorem potential_d (P : C.Gen) (f : R) (e : C.Triad) :
    (P.along (L.potentialTerm f)).ev e = (L.avg (f * (P.along C.determinant).ev e) : ℂ) := rfl

theorem potential_normal (e : C.Triad) (f g : R) :
    ((C.normal f).along (L.potentialTerm g)).ev e =
    ((C.normal g).along (L.potentialTerm f)).ev e := by
  rw [L.potential_d, L.potential_d, C.det_symmetric e f g]

theorem div_zero (X : Vec R) : L.avg (C.div X) = 0 := by
  simp [div, map_sum, L.stokes]

theorem potential_spatial (e : C.Triad) (X : Vec R) (f : R) :
    ((C.spatial X).along (L.potentialTerm f)).ev e = -(L.potentialTerm (C.lapse X f)).ev e := by
  rw [L.potential_d, C.det_spatial, L.potential_ev, rate, ← Complex.ofReal_neg]
  congr 1
  have hz := L.div_zero ((f * C.det e) • X)
  rw [C.div_mul, C.dir_mul] at hz
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add]
  unfold lapse
  convert hz using 2
  ring

#print axioms det_deriv
#print axioms det_symmetric
#print axioms det_spatial
#print axioms potential_normal
#print axioms potential_spatial
end Integral
end Chart
end Electric
