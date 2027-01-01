import TorusOrbitBoundInf

/-! # Continuity from the trials and canonical orbit detectors -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)} {M : ℝ}

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


variable {E : ℝ → Labels → ℝ}
open scoped Real

theorem Trial.sample_continuous (P : Trial T R) (ht : |t| ≤ T) :
    Continuous (P.sample t) := by
  have hc : Continuous (P.val t).value := continuous_iff_continuousAt.mpr
    fun z => ((P.jet t ht).diff (mem_univ z)).continuousAt
  have hp : Continuous (fun y : Labels => y ∘ embed R) :=
    continuous_pi fun i => continuous_apply (embed R i)
  exact hc.comp hp

theorem continuous_trials {e : Labels → ℝ}
    (h : ∀ ε > 0, ∃ (R : Finset Site) (P : Trial T R), ∀ z,
      |e z - P.sample t z| ≤ ε) (ht : |t| ≤ T) : Continuous e := by
  refine continuous_iff_continuousAt.mpr fun z => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R,P,hP⟩ := h (ε/3) (by positivity)
  filter_upwards [(P.sample_continuous ht).continuousAt.eventually
    (Metric.ball_mem_nhds (P.sample t z) (show 0 < ε/3 by positivity))] with y hy
  have hs := Metric.mem_ball.mp hy
  rw [Real.dist_eq] at hs
  refine (dist_triangle4 _ (P.sample t y) (P.sample t z) _).trans_lt ?_
  simp only [Real.dist_eq]
  rw [abs_sub_comm (P.sample t z)]
  linarith only [hs,hP y,hP z]

theorem Barrier.target_continuous (p : Barrier T D C β ρ w F)
    (ht : |t| ≤ T) : Continuous (F t).value := by
  refine continuous_trials (fun ε hε => ?_) ht
  obtain ⟨R,P,hP⟩ := p.trials ε hε
  exact ⟨R,P,hP.close t ht⟩

theorem PointTests.continuous (p : PointTests T D C β ρ w E)
    (ht : |t| ≤ T) : Continuous (E t) := by
  refine continuous_trials (fun ε hε => ?_) ht
  obtain ⟨R,P,hP⟩ := p ε hε
  exact ⟨R,P,hP.1 t ht⟩

theorem PointTests.minimum (p : PointTests T D C β ρ w E) :
    ∃ F, OrbitMinimum T E F := by
  classical
  letI := AntiWick.Infinite.allMode_countable
  obtain ⟨R,P,hP⟩ := p 1 zero_lt_one
  have he (t : ℝ) : ∃ A : Detector, |t| ≤ T → A.value = orbitFloor (E t) := by
    by_cases ht : |t| ≤ T
    · have hc := p.continuous ht
      refine ⟨{ value := orbitFloor (E t)
                cap := 1+P.cap
                measurable := (orbitFloor_continuous hc).measurable
                invariant := orbitFloor_invariant hc
                bounded := ?_ },fun _ => rfl⟩
      intro z
      obtain ⟨θ,_,hθ⟩ := (orbitFloor_least hc z).1
      dsimp only at hθ
      rw [← hθ]
      have hs := hP.1 t ht (shiftLabel θ z)
      have hb : |P.sample t (shiftLabel θ z)| ≤ P.cap := P.size t _
      linarith only [hb,(abs_sub_abs_le_abs_sub _ _).trans hs]
    · exact ⟨{ value := fun _ => 0
               cap := 0
               measurable := measurable_const
               invariant := fun _ _ _ => rfl
               bounded := fun _ => (abs_zero : |(0:ℝ)| = 0).le },fun h => (ht h).elim⟩
  choose F hF using he
  refine ⟨F,?_,?_⟩
  · intro t ht z θ
    rw [hF t ht]
    exact orbitFloor_le (p.continuous ht) z θ
  · intro t ht z
    rw [hF t ht]
    exact (orbitFloor_least (p.continuous ht) z).1

#print axioms PointTests.minimum
end ADM.Quantum.Osgood
