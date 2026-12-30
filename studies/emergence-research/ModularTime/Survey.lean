import ModularTime.Exceptional
import ModularTime.Population
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! In a projective chart fix one nonzero coordinate to one and
retain the common population as a free real parameter. -/
namespace ModularTime.Dates
open Set Real Finset MeasureTheory Module
open scoped ComplexConjugate
noncomputable section
variable {d n : ℕ}
variable (E : Fin (d+1) → ℝ) (R : Fin (d+1) → Fin (d+1) → ℂ)

abbrev Parameters (d : ℕ) := (Fin d → ℂ) × ℝ

def line (i : Fin (d+1)) (p : Parameters d) : Fin (d+1) → ℂ :=
  Fin.insertNth (α := fun _ => ℂ) i 1 p.1

def jet (i : Fin (d+1)) (k : ℕ) (x : Parameters d × ℝ) :=
  (sumDeriv E R (line i x.1) k x.2).re - if k = 0 then x.1.2 else 0

theorem smooth_line (i j : Fin (d+1)) :
    ContDiff ℝ 1 (fun x : Parameters d × ℝ => line i x.1 j) := by
  by_cases h : j = i
  · simpa [h,line] using (contDiff_const (𝕜 := ℝ) (n := 1)
      (E := Parameters d × ℝ) (c := (1:ℂ)))
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  simp only [line,Fin.insertNth_apply_succAbove]
  exact (contDiff_apply ℝ ℂ k).comp (contDiff_fst.comp contDiff_fst)

theorem smooth_jet (i : Fin (d+1)) (k : ℕ) : ContDiff ℝ 1 (jet E R i k) := by
  have s : ContDiff ℝ 1 (fun x : Parameters d × ℝ => sumDeriv E R (line i x.1) k x.2) := by
    apply ContDiff.sum (f := fun j (x : Parameters d × ℝ) =>
      coefficient E R (line i x.1) x.2 j * frequency E j ^ k)
    intro j _
    have t : ContDiff ℝ 1 (fun x : Parameters d × ℝ => cell E R x.2 j) :=
      contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp)
    exact (((Complex.conjCLE.contDiff.comp (smooth_line i j.1)).mul t).mul
      (smooth_line i j.2)).mul contDiff_const
  exact (Complex.reCLM.contDiff.comp s).sub (by
    by_cases eq : k = 0
    · simp only [eq,if_true]; exact contDiff_snd.comp contDiff_fst
    simp only [eq,if_false]
    exact contDiff_const)

theorem jet_d (i : Fin (d+1)) (p : Parameters d) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x => jet E R i k (p,x)) (jet E R i (k+1) (p,t)) t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (sum_d E R (line i p) k t)
  simp only [jet,Nat.succ_ne_zero,if_false,sub_zero]
  exact h.sub_const _

theorem parameter_count (d : ℕ) : finrank ℝ (Parameters d) = 2*d+1 := by
  simp [Parameters,finrank_prod,finrank_pi_fintype,Nat.mul_comm]

theorem chart_null (h : Function.Injective E) (v : visible R) (r : hermitian R)
    (i : Fin (d+1)) (enough : 2*(d+1) ≤ n) :
    volume (bad (jet E R i) {p | several (line i p)} n) = 0 := by
  refine eliminate _ (smooth_jet E R i) (jet_d E R i) ?_ (by rw [parameter_count];omega)
  intro p good t vanish
  exact nonflat E R h v r _ good t (fun k => by simpa [jet] using vanish (k+1))

end
end ModularTime.Dates
