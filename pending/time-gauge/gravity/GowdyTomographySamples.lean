import GowdyTomographyDesign
import ConeReadTrials

/-! # Independent repetitions on the finite binary experiment

A setting uses N fresh copies. Its count has the mean and pair probabilities
required by the shared Bernoulli bound. A finite union bound then controls
both log-area errors simultaneously.
-/
noncomputable section
namespace ADM.Gowdy.Endpoints.Tomography
open Weyl (Time)
open Real MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
open ProbabilityTheory ADM.Cone.Volume.Read

abbrev Test.Rows (T : Test) (N : ℕ) := ↥T.settings × Fin N
abbrev Test.Data (T : Test) (N : ℕ) := T.Rows N → Bool
def Test.design (T : Test) (N : ℕ) (j : T.Rows N) : Setting := j.1.val

theorem Test.design_allowed (T : Test) (N : ℕ) (j : T.Rows N) : Allowed (T.design N j) :=
  T.valid j.1.val j.1.property

theorem Test.sizes (T : Test) (N : ℕ) :
    Fintype.card (T.Rows N) = T.settings.card*N ∧
    Fintype.card (T.Counts N) = (N+1)^T.settings.card := by simp [Rows,Counts]

variable {T : Test} {N : ℕ} {z : Point} {K : Set Point} {δ ρ : ℝ}

def Test.yes (T : Test) (a : T.settings) (i : Fin N) : Set (T.Data N) := {ω | ω (a,i) = true}

theorem Test.trials (T : Test) (N : ℕ) (z : Point) (a : T.settings) :
    Trials.Bernoulli (experiment (T.design N) z) (T.yes a) (chance z a.val) := by
  let μ := fun j : T.Rows N => bit z (T.design N j)
  have he (i : Fin N) : experiment (T.design N) z (T.yes a i) = bit z a.val {true} :=
    (measurePreserving_eval μ (a,i)).measure_preimage (measurableSet_singleton _).nullMeasurableSet
  have hm (i : Fin N) : (experiment (T.design N) z).real (T.yes a i) = chance z a.val := by
    rw [measureReal_def,he]
    exact bit_true z a.val
  refine ⟨fun _ => (Set.to_countable _).measurableSet,hm,fun i j hij => ?_⟩
  have h : iIndepFun (fun i : T.Rows N => fun ω : T.Data N => ω i) (experiment (T.design N) z) :=
    iIndepFun_pi (X := fun _ : T.Rows N => @id Bool) (μ := μ)
      (fun _ => measurable_id.aemeasurable)
  have h' : experiment (T.design N) z (T.yes a i ∩ T.yes a j) =
      experiment (T.design N) z (T.yes a i) * experiment (T.design N) z (T.yes a j) :=
    (h.indepFun (show (a,i) ≠ (a,j) by simp [hij])).measure_inter_preimage_eq_mul {true} {true}
      (measurableSet_singleton _) (measurableSet_singleton _)
  rw [measureReal_def,h',ENNReal.toReal_mul,← measureReal_def,← measureReal_def,hm,hm,sq]

def Test.count (T : Test) (ω : T.Data N) : T.Counts N := fun a =>
  ⟨(Finset.univ.filter fun i => ω (a,i) = true).card,
    Nat.lt_succ_of_le (by
      simpa using Finset.card_filter_le Finset.univ (fun i => ω (a,i) = true))⟩

theorem Test.count_eq (T : Test) (ω : T.Data N) (a : T.settings) :
    Trials.average (T.yes a) ω = ((T.count ω a).val:ℝ)/N := by
  unfold Trials.average Trials.hit count yes
  simp only [Set.indicator,Set.mem_setOf_eq,Pi.one_apply,Finset.sum_boole]

def Test.decode (T : Test) (D : T.Counts N → Answer) (ω : T.Data N) : ℝ × ℝ :=
  output (D (T.count ω))

theorem Test.measurable_decode (T : Test) (D : T.Counts N → Answer) :
    Measurable (T.decode D) := measurable_of_countable _

def failure {Ω : Type} (read : Ω → ℝ × ℝ) (z : Point) (δ : ℝ) : Set Ω :=
  {ω | δ ≤ dist (logs z) (read ω)}

theorem failure_iff {Ω : Type} {read : Ω → ℝ × ℝ} {ω : Ω} :
    ω ∈ failure read z δ ↔ δ ≤ |log z.1 - (read ω).1| ∨ δ ≤ |log z.2 - (read ω).2| := by
  simp [failure,logs,Prod.dist_eq,Real.dist_eq]

def Test.risk (T : Test) (N : ℕ) := (T.settings.card:ℝ)/(4*(N:ℝ)*(T.tol:ℝ)^2)

theorem Test.Accurate.failure_bound {D : T.Counts N → Answer} (h : T.Accurate K δ D)
    (hz : z ∈ K) (hN : 0 < N) :
    (experiment (T.design N) z).real (failure (T.decode D) z δ) ≤ T.risk N := by
  let bad := fun a : T.settings => {ω : T.Data N |
    (T.tol:ℝ) < |chance z a.val - Trials.average (T.yes a) ω|}
  have he : failure (T.decode D) z δ ⊆ ⋃ a ∈ Finset.univ, bad a := by
    intro ω hω
    by_contra hh
    apply not_lt.mpr hω (h z hz (T.count ω) ?_)
    intro a
    rw [← T.count_eq]
    exact not_lt.mp fun h' => hh (mem_iUnion₂.mpr ⟨a,Finset.mem_univ a,h'⟩)
  refine (measureReal_mono he).trans ((measureReal_biUnion_finset_le _ bad).trans ?_)
  have hp : (0:ℝ) < T.tol := by exact_mod_cast T.pos
  calc
    _ ≤ ∑ _a : T.settings, 1/(4*(N:ℝ)*(T.tol:ℝ)^2) :=
      Finset.sum_le_sum fun a _ => (T.trials N z a).error_bound hN hp
    _ = T.risk N := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,risk]
      simp

theorem Test.risk_le (T : Test) (hr : 0 < ρ) (hN : 0 < N)
    (hn : (T.settings.card:ℝ)/(4*(T.tol:ℝ)^2*ρ) ≤ (N:ℝ)) :
    T.risk N ≤ ρ := by
  have he : (0:ℝ) < T.tol := by exact_mod_cast T.pos
  have h := (div_le_iff₀ (by positivity : 0 < 4*(T.tol:ℝ)^2*ρ)).mp hn
  unfold risk
  exact (div_le_iff₀ (by positivity)).mpr (h.trans_eq (by ring))

#print axioms Test.design_allowed
#print axioms Test.sizes
#print axioms Test.trials
#print axioms Test.count_eq
#print axioms Test.measurable_decode
#print axioms failure_iff
#print axioms Test.Accurate.failure_bound
#print axioms Test.risk_le
end ADM.Gowdy.Endpoints.Tomography
