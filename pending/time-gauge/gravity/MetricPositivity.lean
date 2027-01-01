import MetricForm
import MetricOperators

/-!
# Obstruction on the metric polynomial domain

Use the actual quantum operators on functions of the configurations.
The only extra geometric identity for the uncorrected normal is its
contraction on the volume with itself. No potential is restricted.
-/

noncomputable section
namespace Wheeler.Positivity
open FieldTest Domain

variable {Q L K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def unit (x : Q → L → ℝ) := wave x (.lit 1) (.lit 0)
def atom (x : Q → L → ℝ) (v : L) := wave x (.atom v) (.lit 0)

theorem unit_apply (x : Q → L → ℝ) (q : Q) : (unit x).val q = 1 := by
  simp [unit, wave, amp]

theorem atom_apply (x : Q → L → ℝ) (v : L) (q : Q) :
    (atom x v).val q = (x q v : ℂ) := by simp [atom, wave, amp]

private theorem mult_preserves (x : Q → L → ℝ) (v : L) :
    Preserves x (Poly.mul (.atom v)) where
  eq h q := by simp [h q]
  add := by intros; simp [mul_add]
  smul := by intros; simp; ring

/-- Multiplication by a real local integral, after identifying equal functions. -/
def mult (x : Q → L → ℝ) (v : L) : Module.End ℂ (Wave x) := (mult_preserves x v).op

theorem mult_wave (x : Q → L → ℝ) (v : L) (a b : Poly L) :
    mult x v (wave x a b) = wave x (.mul (.atom v) a) (.mul (.atom v) b) :=
  (mult_preserves x v).op_wave a b

theorem mult_apply (x : Q → L → ℝ) (v : L) (p : Wave x) (q : Q) :
    (mult x v p).val q = (x q v : ℂ) * p.val q := by
  obtain ⟨a, b, rfl⟩ := Domain.cases x p
  rw [mult_wave]
  simp [wave, amp]
  ring

theorem mult_unit (x : Q → L → ℝ) (v : L) : mult x v (unit x) = atom x v := by
  apply Subtype.ext
  funext q
  rw [mult_apply, unit_apply, mul_one, atom_apply]

theorem not_injective {x : Q → L → ℝ} {v : L} {J : Wave x →ₗ[ℂ] K}
    (z : J (atom x v) = 0) {q : Q} (nz : x q v ≠ 0) : ¬ Function.Injective J := by
  intro inj
  have e := inj (z.trans (map_zero J).symm)
  have a := atom_apply x v q
  rw [e] at a
  exact nz (Complex.ofReal_eq_zero.mp a.symm)

variable {V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
  {C : Calculus Q L V P} {J : Wave C.value →ₗ[ℂ] K}

/-- The commutator on the common domain keeps only the kinetic cross term. -/
theorem comm_wave (loc : C.Locality) (n : C.Normal) (v : L) (a b : Poly L) (q : Q) :
    (comm (Calculus.H loc n) (mult C.value v) (wave C.value a b)).val q =
      -2 * amp C.value (Poly.gamma n.N (.atom v) a) (Poly.gamma n.N (.atom v) b) q := by
  rw [comm_apply, mult_wave, Calculus.H_wave, Calculus.H_wave, mult_wave]
  simp [wave, amp]
  ring

theorem comm_unit (loc : C.Locality) (n : C.Normal) (v : L) :
    comm (Calculus.H loc n) (mult C.value v) (unit C.value) = 0 := by
  apply Subtype.ext
  funext q
  rw [unit, comm_wave]
  simp [amp]

/-- The sign and coefficient use the density-one DeWitt contraction,
    with the gravitational constant and ℏ set to one. -/
theorem comm_volume (loc : C.Locality) (n : C.Normal) (v : L)
    (hΓ : ∀ q, C.value q (n.N v v) = -3 / 8 * C.value q v) :
    comm (Calculus.H loc n) (mult C.value v) (atom C.value v) =
      ((3 / 4 : ℝ) : ℂ) • atom C.value v := by
  apply Subtype.ext
  funext q
  rw [atom, comm_wave]
  simp [amp, wave, hΓ]
  ring

/-- Symmetry of the given Wheeler Hamiltonian and real volume multiplier
    alone forces the one-atom volume wave to be null. -/
theorem volume_null (loc : C.Locality) (n : C.Normal) (v : L)
    (hΓ : ∀ q, C.value q (n.N v v) = -3 / 8 * C.value q v)
    (hH : formSymmetric J (Calculus.H loc n)) (hV : formSymmetric J (mult C.value v)) :
    J (atom C.value v) = 0 := by
  rw [← mult_unit]
  apply comm_null hH hV (unit C.value) (a := 3 / 4) (c := 0) (by norm_num)
  · rw [comm_unit, Complex.ofReal_zero, zero_smul]
  · rw [mult_unit, comm_volume loc n v hΓ, Complex.ofReal_zero, zero_smul, add_zero]

theorem no_faithful (loc : C.Locality) (n : C.Normal) (v : L)
    (hΓ : ∀ q, C.value q (n.N v v) = -3 / 8 * C.value q v)
    (hH : formSymmetric J (Calculus.H loc n)) (hV : formSymmetric J (mult C.value v))
    {q : Q} (nz : C.value q v ≠ 0) : ¬ Function.Injective J :=
  not_injective (volume_null loc n v hΓ hH hV) nz

#print axioms mult_apply
#print axioms comm_wave
#print axioms comm_unit
#print axioms comm_volume
#print axioms volume_null
#print axioms no_faithful
end Wheeler.Positivity
