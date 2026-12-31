import SliceProperExactLower

/-! # The sharp zero-error threshold for signed normal proper time -/
noncomputable section
namespace ADM.Slice.Proper
open Set Filter Pair Resolve GroupLaw
open Confidence
open scoped Topology InnerProductSpace
open Quantum.Motion (Launch)
open Quantum.TorusAtlas (Atlas Gauge)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1350000

variable {s c a p T ε t r d e L B : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}
variable {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {U : ℝ → Op E} {v : E} {M : Event.Measurement ℝ E} {D : Detector ι E}

/-- A single output determined by the two calibrated endpoint slices.
It does not depend on a gauge witness, the state, or the unknown time. -/
def reportCenter (u : Atlas s c) (γ : ℝ → Quantum.TorusAtlas.State) (T : ℝ) : ℝ :=
  (encode u γ T (-(T/4)) + encode u γ T (T/4))/2

def midpointDetector (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (u : Atlas s c) (γ : ℝ → Quantum.TorusAtlas.State) (T : ℝ) :
    Detector Unit E :=
  relabel (fun _ => reportCenter u γ T) (Harmonic.constantZero E)

variable (q : Launch u a j p T ε γ) (b : Gauge u)
include q

theorem reportCenter_eq :
    reportCenter u γ T = (τ b γ (-(T/4)) + τ b γ (T/4))/2 := by
  have ht : |T/4| ≤ T := by
    rw [abs_of_pos (by linarith [q.duration] : 0 < T/4)]
    linarith [q.duration]
  rw [reportCenter,encode_exact q b (show |-(T/4)| ≤ T by rwa [abs_neg]),encode_exact q b ht]

theorem midpoint_accuracy (ht : |t| ≤ T/4) :
    |reportCenter u γ T - τ b γ t| ≤ spanTime b γ T / 2 := by
  have hmem := abs_le.mp ht
  have hT : T/4 ≤ T := by linarith [q.duration]
  have hsub : Icc (-(T/4)) (T/4) ⊆ Icc (-T) T := Icc_subset_Icc (neg_le_neg hT) hT
  have hm : -(T/4) ≤ T/4 := by linarith [q.duration]
  have hs := (strict q b).monotoneOn
  have hl := hs (hsub (left_mem_Icc.mpr hm)) (hsub hmem) hmem.1
  have hr := hs (hsub hmem) (hsub (right_mem_Icc.mpr hm)) hmem.2
  rw [reportCenter_eq q b,spanTime,abs_le]
  constructor <;> linarith only [hl,hr]

/-- At equality both endpoints are accepted because tolerance windows
are closed. The same single-outcome instrument works for every input. -/
theorem midpoint_exact (hu : GroupLaw U) (hv : ‖v‖ = 1) (hL : spanTime b γ T ≤ 2*d) :
    Records b γ U (midpointDetector E u γ T) v T d 0 := by
  intro t ht
  have hg : (midpointDetector E u γ T).good d (τ b γ t) = Finset.univ := by
    ext i
    simp only [Detector.mem_good,Finset.mem_univ,iff_true]
    change |reportCenter u γ T - τ b γ t| ≤ d
    exact (midpoint_accuracy q b ht).trans (by linarith only [hL])
  rw [Detector.success,hg,(midpointDetector E u γ T).total,ContinuousLinearMap.one_apply,
    show (⟪U t v,U t v⟫_ℂ).re = ‖U t v‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,
    hu.avg_orbit_norm,hv,one_pow,sub_zero]

/-- Exact success is possible if and only if one closed tolerance window
covers the actual proper duration. No energy-domain assumption is made on v. -/
theorem perfect_iff (hu : GroupLaw U) (hl : Lower U L) (hv : ‖v‖ = 1) (hd : 0 ≤ d) :
    (∃ M : Event.Measurement ℝ E, EventRecords b γ U M v T d 0) ↔
      τ b γ (T/4) - τ b γ (-(T/4)) ≤ 2*d := by
  constructor
  · rintro ⟨M,hM⟩
    by_contra! hL
    obtain ⟨m,hm,hgap⟩ := event_gap q b hu hl hv hd hL
    exact hm.not_ge (hgap M 0 hM)
  · intro hL
    exact ⟨_,(discrete_records b).mpr (midpoint_exact q b hu hv hL)⟩

theorem finite_perfect_iff (hu : GroupLaw U) (hl : Lower U L) (hv : ‖v‖ = 1) (hd : 0 ≤ d) :
    (∃ (κ : Type) (_ : Fintype κ) (D : Detector κ E), Records b γ U D v T d 0) ↔
      τ b γ (T/4) - τ b γ (-(T/4)) ≤ 2*d := by
  constructor
  · rintro ⟨κ,hκ,D,hD⟩
    exact (perfect_iff q b hu hl hv hd).mp ⟨_,(discrete_records b).mpr hD⟩
  · exact fun hL => ⟨Unit,inferInstance,_,midpoint_exact q b hu hv hL⟩

#print axioms reportCenter_eq
#print axioms midpoint_accuracy
#print axioms midpoint_exact
#print axioms perfect_iff
#print axioms finite_perfect_iff
end ADM.Slice.Proper
