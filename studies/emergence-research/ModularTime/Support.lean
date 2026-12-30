import ModularTime.Predictor
import ModularTime.Capacity

/-! Remove zero populations on either side of an amplitude matrix.
In particular a rank-deficient signal is allowed throughout. -/
namespace ModularTime.Physical
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo SignalRead MeasureTheory Real DateBit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace ComplexConjugate
noncomputable section
variable {d : ℕ} {C : Clock d} {L : ℝ}

abbrev supp (p : Fin d → ℝ) := {i // 0 < p i}

theorem trim {M : Type} [AddCommMonoid M] {p : Fin d → ℝ}
    (nonneg : ∀ i, 0 ≤ p i) (f : Fin d → M) (h : ∀ i, p i = 0 → f i = 0) :
    ∑ i : supp p, f i.val = ∑ i, f i := by
  have e := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < p i) f
  have z : ∑ i : {i // ¬ 0 < p i}, f i.val = 0 :=
    sum_eq_zero fun i _ => h i.val (le_antisymm (not_lt.mp i.property) (nonneg _))
  rwa [z,add_zero] at e

theorem ent_trim {p : Fin d → ℝ} (nonneg : ∀ i, 0 ≤ p i) :
    Mixed.entropy (fun i : supp p => p i.val) = Mixed.entropy p :=
  congrArg Neg.neg (trim nonneg (fun i => p i * log (p i)) (by intro i h; simp [h]))

variable (R : Orbit C)
def single : Ensemble 1 (Fin d) where
  state _ := R.init
  ps _ := R.ps
  tr _ := normalized R

def amp := (single R).amp 0
def spectrum := (single R).weights 0

theorem positive (j) : 0 ≤ spectrum R j := (single R).wt 0 j
theorem out : amp R * (amp R)ᴴ = R.init := (single R).output _
theorem inside : (amp R)ᴴ * amp R = D (spectrum R) := (single R).inside _

theorem left_sum (i) : ∑ j, ‖amp R i j‖^2 = C.p i := by
  have a := congrArg (fun M => M i i) (out R)
  change (amp R * (amp R)ᴴ) i i = R.init i i at a
  rw [R.diag, Matrix.mul_apply] at a
  simp only [conjTranspose_apply,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_sum] at a
  exact Complex.ofReal_injective a

theorem right_sum (j) : ∑ i, ‖amp R i j‖^2 = spectrum R j := by
  have a := congrArg (fun M => M j j) (inside R)
  change ((amp R)ᴴ * amp R) j j = D (spectrum R) j j at a
  rw [D,diagonal_apply_eq,Matrix.mul_apply] at a
  simp only [conjTranspose_apply,Complex.star_def,Mixed.cnorm,← Complex.ofReal_sum] at a
  exact Complex.ofReal_injective a

theorem absent_row {i} (h : C.p i = 0) (j) : amp R i j = 0 := by
  have a := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖amp R i k‖)).mp
    ((left_sum R i).trans h) j (mem_univ _)
  simpa using a

theorem absent_col {j} (h : spectrum R j = 0) (i) : amp R i j = 0 := by
  have a := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖amp R k j‖)).mp
    ((right_sum R j).trans h) i (mem_univ _)
  simpa using a

def mark (i : supp C.p) (j : supp (spectrum R)) : ℂ :=
  amp R i.val j.val / (√(C.p i.val):ℂ)

theorem rescale (i : supp C.p) (z : ℂ) :
    C.p i.val * ‖z / (√(C.p i.val):ℂ)‖^2 = ‖z‖^2 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs,Real.sq_sqrt i.property.le,
    mul_div_cancel₀ _ i.property.ne']

theorem marked (i : supp C.p) (j : supp (spectrum R)) :
    C.p i.val * ‖mark R i j‖^2 = ‖amp R i.val j.val‖^2 := rescale i _

theorem unit_mark (i : supp C.p) : Mixed.size (mark R i) = 1 := by
  apply mul_left_cancel₀ i.property.ne'
  simp only [Mixed.size,mul_sum,marked,mul_one]
  exact (trim (positive R) (fun j => ‖amp R i.val j‖^2)
    (by intro j h; simp [absent_col R h])).trans (left_sum R _)

theorem diagonal (j : supp (spectrum R)) :
    ∑ i : supp C.p, C.p i.val * ‖mark R i j‖^2 = spectrum R j.val := by
  simp only [marked]
  exact (trim C.pos (fun i => ‖amp R i j.val‖^2)
    (by intro i h; simp [absent_row R h])).trans (right_sum R _)

theorem overlap (i j : supp C.p) :
    Mixed.dot (mark R i) (mark R j) =
      R.init j.val i.val / ((√(C.p i.val):ℂ) * ↑(√(C.p j.val))) := by
  simp only [Mixed.dot,mark,map_div₀,Complex.conj_ofReal,div_mul_div_comm,← sum_div]
  rw [← out R,Matrix.mul_apply]
  congr 1
  refine (trim (positive R) (fun k => conj (amp R i.val k)*amp R j.val k)
    (by intro k h;simp [absent_col R h])).trans ?_
  exact sum_congr rfl fun k _ => mul_comm _ _

end
end ModularTime.Physical
