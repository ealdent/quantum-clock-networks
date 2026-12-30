import GowdySplitLaw
import GowdyPhysical
import GowdyNormal

/-! # The scaled and raw position laws come from one physical history

The conversion from dimensionless quadratures x to y is the same at
all areas. The conversion to q uses the unknown endpoint t.
-/
noncomputable section
namespace ADM.Gowdy.Physical
open MeasureTheory ProbabilityTheory Set UV Position₂ ADM.Quantum.HJ
open Weyl (Time)
open scoped NNReal ENNReal Topology
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 240000

def distribution (s t : Time) : Measure Config := born (observe (state s t).val)
def variance (s t : Time) (n : ℕ) : ℝ≥0 :=
  ⟨(Fock.transfer s t n).position/2, by unfold Step.position; positivity⟩
def marginal (s t : Time) (n : ℕ) := gaussianReal 0 (variance s t n)
instance probability (s t : Time) (n : ℕ) : IsProbabilityMeasure (marginal s t n) := by
  unfold marginal
  infer_instance

theorem distribution_eq (s t : Time) :
    distribution s t = Measure.infinitePi (fun n => (marginal s t n).prod (marginal s t n)) := by
  obtain ⟨a,ha,hv⟩ := state_phase s t
  unfold distribution
  rw [hv,map_smul]
  change Position.born (a • _) = _
  rw [Fock.born_phase _ ha]
  refine (evolved_pair (Fock.one s t) (Fock.one s t) (two_allowed s t)).trans ?_
  congr 1
  funext n
  have he : Position.born (Fock.one s t n Weyl.vacuum) = marginal s t n :=
    Fock.born_step _ (Fock.determinant s t n)
  rw [he]

instance distribution_probability (s t : Time) : IsProbabilityMeasure (distribution s t) := by
  rw [distribution_eq]
  infer_instance

def convert (c : Tower) : Config → Paired :=
  (Prod.map (Sample.scale c) (Sample.scale c)) ∘ unzip

theorem convert_measurable (c : Tower) : Measurable (convert c) :=
  ((Sample.measurable_scale c).prodMap (Sample.measurable_scale c)).comp unzip_measurable

private theorem single (s t : Time) (c σ : Tower)
    (hv : ∀ n, c n^2 * ((Fock.transfer s t n).position/2) = σ n^2) :
    (Measure.infinitePi (marginal s t)).map (Sample.scale c) = Sample.law σ := by
  let f (n : ℕ) (x : ℝ) := c n * x
  have hf (n : ℕ) : Measurable (f n) := measurable_id'.const_mul _
  rw [Sample.law_product]
  unfold Sample.scale
  rw [Measure.infinitePi_map_pi _ hf]
  congr 1
  funext n
  simp only [f,marginal,gaussianReal_map_const_mul,mul_zero]
  congr 1
  exact Subtype.ext (hv n)

theorem converted (s t : Time) (c σ : Tower)
    (hv : ∀ n, c n^2 * ((Fock.transfer s t n).position/2) = σ n^2) :
    (distribution s t).map (convert c) = (Sample.law σ).prod (Sample.law σ) := by
  rw [distribution_eq,convert,← Measure.map_map
    ((Sample.measurable_scale c).prodMap (Sample.measurable_scale c)) unzip_measurable,
    unzip_law,← Measure.map_prod_map _ _ (Sample.measurable_scale c) (Sample.measurable_scale c),
    single s t c σ hv]

def scaledUnits (i : ℕ) := 1/Real.sqrt (freq i)
def rawUnits (t : Time) (i : ℕ) := 1/Real.sqrt (freq i * t)

theorem scaled_law (s t : Time) : (distribution s t).map (convert scaledUnits) = bothY s t := by
  apply converted
  intro i
  have h := freq_pos i
  rw [scaledUnits,div_pow,Real.sq_sqrt h.le,sigmaY_sq,Fock.transfer]
  ring

theorem raw_law (s t : Time) : (distribution s t).map (convert (rawUnits t)) = bothQ s t := by
  apply converted
  intro i
  have h := mul_pos (freq_pos i) t.property
  rw [rawUnits,div_pow,Real.sq_sqrt h.le,sigmaQ_sq s.property t.property,Fock.transfer]
  field_simp [freq_pos i,t.property]

#print axioms distribution_eq
#print axioms converted
#print axioms scaled_law
#print axioms raw_law
end ADM.Gowdy.Physical
