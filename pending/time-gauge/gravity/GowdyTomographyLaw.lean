import GowdyDetector

/-! # Repeated physical interference tests for two unknown endpoints

Each entry in the design specifies a fresh preparation and a two-outcome
measurement. The probability parameter is the quantum effect evaluated
in the evolved, translation-invariant state.
-/
noncomputable section
namespace ADM.Gowdy.Endpoints.Tomography
open Weyl (Time)
open Real MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000

abbrev Point := Time × Time
abbrev Setting := ℕ × ℝ
def Allowed (a : Setting) : Prop := a.2 ∈ ({-1,0,1} : Finset ℝ)

def logs (z : Point) : ℝ × ℝ := (log z.1,log z.2)
def chance (z : Point) (a : Setting) := reading z.1 z.2 a.1 a.2

theorem logs_continuous : Continuous logs := by
  have hc : Continuous (fun t : Time => log t) :=
    continuous_subtype_val.log fun t => ne_of_gt t.property
  exact (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)

theorem logs_injective : Function.Injective logs := by
  intro z w h
  have h₁ : log z.1 = log w.1 := congrArg Prod.fst h
  have h₂ : log z.2 = log w.2 := congrArg Prod.snd h
  exact Prod.ext (Subtype.ext (by rw [← exp_log z.1.property,← exp_log w.1.property,h₁]))
    (Subtype.ext (by rw [← exp_log z.2.property,← exp_log w.2.property,h₂]))

theorem chance_eq (z : Point) (a : Setting) :
    chance z a = response (UV.scaled (UV.freq a.1) z.1 z.2) a.2 :=
  reading_eq _ _ _ _

theorem chance_bounds (z : Point) (a : Setting) : 0 ≤ chance z a ∧ chance z a ≤ 1 := by
  have h := look_effect a.1 (Physical.evolve z.1 z.2 (prepare a.1 a.2))
  rw [LinearIsometryEquiv.norm_map,prepare_unit,one_pow] at h
  exact h

theorem chance_continuous (a : Setting) : Continuous (fun z => chance z a) := by
  have hf : Continuous (fun z : Point => (z.1,z.2,prepare a.1 a.2)) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have hc := Physical.evolve_joint.comp hf
  have hu := (((Binary.splitter Physical.fixed.subtypeₗᵢ
    (Physical.Local a.1 eye)).continuous.comp hc).norm.pow 2)
  simpa only [Function.comp_def,chance,reading,look,Binary.test_prob] using hu

theorem chance_diagonal (s r : Time) (a : Setting) :
    chance (s,s) a = chance (r,r) a := by
  simp only [chance,reading,Physical.evolve_self]

def bit (z : Point) (a : Setting) : Measure Bool :=
  ENNReal.ofReal (chance z a) • Measure.dirac true +
  ENNReal.ofReal (1-chance z a) • Measure.dirac false

instance bit_probability (z : Point) (a : Setting) : IsProbabilityMeasure (bit z a) := by
  obtain ⟨hl,hu⟩ := chance_bounds z a
  constructor
  simp [bit,← ENNReal.ofReal_add hl (sub_nonneg.mpr hu)]

theorem bit_true (z : Point) (a : Setting) : (bit z a).real {true} = chance z a := by
  simp [bit,measureReal_def,ENNReal.toReal_ofReal (chance_bounds z a).1]

theorem bit_false (z : Point) (a : Setting) : (bit z a).real {false} = 1-chance z a := by
  simp [bit,measureReal_def,ENNReal.toReal_ofReal (sub_nonneg.mpr (chance_bounds z a).2)]

variable {ι : Type} [Fintype ι]

def experiment (d : ι → Setting) (z : Point) : Measure (ι → Bool) :=
  Measure.pi fun i => bit z (d i)

instance experiment_probability (d : ι → Setting) (z : Point) :
    IsProbabilityMeasure (experiment d z) := by unfold experiment; infer_instance

theorem atom (d : ι → Setting) (z : Point) (ω : ι → Bool) :
    (experiment d z).real {ω} = ∏ i, (bit z (d i)).real {ω i} := by
  have he : {ω} = Set.pi univ (fun i => {ω i}) := by
    ext v
    simp [Set.mem_pi,funext_iff]
  rw [he,experiment,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

theorem event_continuous (d : ι → Setting) (A : Set (ι → Bool)) :
    Continuous (fun z => (experiment d z).real A) := by
  classical
  have he (z : Point) : (experiment d z).real A =
      ∑ ω ∈ (Set.toFinite A).toFinset, (experiment d z).real {ω} := by
    have hd : (↑(Set.toFinite A).toFinset : Set (ι → Bool)).PairwiseDisjoint
        (fun ω => ({ω} : Set (ι → Bool))) :=
      fun _ _ _ _ h => Set.disjoint_singleton.mpr h
    rw [← measureReal_biUnion_finset hd (fun _ _ => measurableSet_singleton _)]
    congr 1
    ext ω
    simp
    rfl
  simp_rw [he,atom]
  refine continuous_finset_sum _ fun ω _ => continuous_finset_prod _ fun i _ => ?_
  cases h : ω i
  · simp only [bit_false]
    exact continuous_const.sub (chance_continuous _)
  · simp only [bit_true]
    exact chance_continuous _

theorem experiment_diagonal (d : ι → Setting) (s r : Time) :
    experiment d (s,s) = experiment d (r,r) := by
  simp only [experiment,bit,chance_diagonal s r]

#print axioms logs_continuous
#print axioms chance_eq
#print axioms chance_bounds
#print axioms chance_continuous
#print axioms chance_diagonal
#print axioms bit_probability
#print axioms bit_true
#print axioms atom
#print axioms event_continuous
#print axioms experiment_diagonal
end ADM.Gowdy.Endpoints.Tomography
