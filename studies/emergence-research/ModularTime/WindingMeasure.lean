import ModularTime.WindingExact
import ModularTime.WindingThree

noncomputable section
namespace ModularTime.Windings
open Real

open MeasureTheory
open scoped ENNReal

def atoms (F q : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/4) • (Measure.dirac (F-4*q) + Measure.dirac F +
    Measure.dirac F + Measure.dirac (F+4*q))

instance atomsProb (F q : ℝ) : IsProbabilityMeasure (atoms F q) := by
  rw [isProbabilityMeasure_iff, atoms, Measure.smul_apply,smul_eq_mul]
  simp only [Measure.add_apply,measure_univ]
  rw [show (1+1+1+1 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem atomicEntry (F q x : ℝ) : entry (atoms F q) x = mix F q x := by
  have i (p : ℝ) : Integrable (fun f => C (f*x)) (Measure.dirac p) := cint _ _
  rw [entry,atoms,integral_smul_measure,
    integral_add_measure (((i _).add_measure (i _)).add_measure (i _)) (i _),
    integral_add_measure ((i _).add_measure (i _)) (i _),
    integral_add_measure (i _) (i _)]
  simp only [integral_dirac,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/4),smul_eq_mul,mix]
  ring

theorem useDesign {t : ℝ} {M q r : ℤ} (p : 0 < (q:ℝ)) (a : 0 < (M:ℝ)) :
    let F : ℝ := 4*M*q+1
    let v : ℝ := (M*r+t)/F
    let e : ℝ := (r-4*q*t)/F
    Design t F q v (1/(8*q)) e (M*q) (M*r) q r := by
  intro F v e
  have hF : 0 < F := by unfold F; positivity
  constructor
  · unfold F; push_cast; ring
  · unfold v; push_cast; field_simp
  · ring
  · unfold v e
    field_simp
    unfold F
    ring
  · field_simp
    norm_num

end ModularTime.Windings

