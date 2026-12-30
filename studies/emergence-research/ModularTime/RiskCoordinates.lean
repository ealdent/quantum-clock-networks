import ModularTime.Support

/-! Retain every predictor outcome even when the signal is singular.
The predictor may rotate its support into the zero eigenspace. -/
namespace ModularTime.Physical
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo SignalRead MeasureTheory Real DateBit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace ComplexConjugate
noncomputable section
variable {d : ℕ} {C : Clock d} {L : ℝ}

variable (R : Orbit C) (V : Frame (Fin d))

theorem orth (p : Fin d → ℝ) (i j : supp p) :
    ∑ k, conj (V.val i.val k) * V.val j.val k = if i = j then 1 else 0 := by
  have e := congrArg (fun M => M j.val i.val) (right V)
  change (V.val * V.valᴴ) j.val i.val = (1 : CMat (Fin d)) j.val i.val at e
  simp only [Matrix.mul_apply,one_apply,Subtype.val_inj,show (j = i) ↔ (i = j) from eq_comm] at e
  exact (sum_congr rfl fun k _ => mul_comm _ _).trans e

theorem coordinates (p : Fin d → ℝ) (a b : supp p → ℂ) :
    ∑ k, conj (Mixed.row (fun j : supp p => V.val j.val k) a) *
        Mixed.row (fun j : supp p => V.val j.val k) b = ∑ i, conj (a i) * b i := by
  simp only [Mixed.row,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ j, (∑ k, conj (V.val j.val k) * V.val i.val k) * (conj (a j)*b i) := by
      simp only [sum_mul]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    _ = _ := by simp [orth]

def experiment : Mixed.Experiment (supp C.p) (supp (spectrum R)) (Fin d) where
  p i := C.p i.val
  s j := spectrum R j.val
  u := mark R
  v k j := V.val j.val k
  positive i := i.property
  faithful j := j.property
  weight := (trim C.pos C.p (fun _ h => h)).trans C.total
  unit := unit_mark R
  diagonal := diagonal R
  change := coordinates V _

theorem readout (i : supp C.p) (k) :
    (experiment R V).w i k = (amp R * V.val) i.val k / (√(C.p i.val):ℂ) := by
  change (∑ j : supp (spectrum R), V.val j.val k * mark R i j) = _
  simp only [mark,← mul_div_assoc,← sum_div]
  rw [Matrix.mul_apply]
  congr 1
  refine (trim (positive R) (fun j => V.val j k * amp R i.val j)
    (by intro j h; simp [absent_col R h])).trans ?_
  exact sum_congr rfl fun j _ => mul_comm _ _

def levels (C : Clock d) (i : supp C.p) := C.energy i.val/π

theorem error_cell (y : Fin d → ℝ) (A : CMat (Fin d)) (i k : Fin d) :
    ‖(D C.energy * A - A * D y) i k‖^2 / π^2 =
      ‖A i k‖^2 * (C.energy i/π-y k/π)^2 := by
  simp only [Matrix.sub_apply,D,diagonal_mul,mul_diagonal]
  rw [mul_comm (A i k),← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    mul_pow,Real.norm_eq_abs,sq_abs,← sub_div,div_pow]
  ring

theorem risk (y : Fin d → ℝ) :
    (experiment R V).risk (levels C) (fun k => y k/π) =
      (‖ket (D C.energy * (amp R * V.val) - amp R * V.val * D y)‖/π)^2 := by
  rw [div_pow,square_sum]
  simp only [Mixed.Experiment.risk,Mixed.Experiment.cost,readout,levels,Finset.sum_div,
    error_cell,mul_sum]
  simp only [experiment,← mul_assoc (C.p _),rescale]
  apply trim C.pos (fun i => ∑ k, ‖(amp R * V.val) i k‖^2 * (C.energy i/π - y k/π)^2)
  intro i h
  simp [Matrix.mul_apply,absent_row R h]

theorem info :
    (experiment R V).information = Mixed.entropy C.p - Mixed.entropy (spectrum R) :=
  congrArg₂ (· - ·) (ent_trim C.pos) (ent_trim (positive R))

end
end ModularTime.Physical
