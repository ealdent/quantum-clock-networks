import TorusGravitonSurveyInference

/-! # What the blind calibration measures on a compact parameter set -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Sample (Hilbert)
open Edge (Parameters angle)
open Real (exp)
variable {s c a x t k h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {n m : ℕ} {i : Site} {y : Hilbert}
open TorusAtlas.Clip.Boundary (particles)
open Sample (ev)
open Edge (travel travel_unit)
variable {K P : Set Parameters} {B : Set Hilbert} {δ : ℝ} {p : Parameters}

namespace Apparatus
variable (A : Apparatus K)
open Edge (elapsed duration expansion cosmological)

theorem durations (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)
    (hK : IsCompact K) (hk : ∀ p ∈ K, p.1 ≠ 0) :
    A.Reports w ρ B K elapsed ∧ A.Reports w ρ B K (duration s) ∧
    A.Reports w ρ B K (fun p => |duration s p|) := by
  have h (p : Parameters) (he : p.2.1 = p.2.2) : elapsed p = 0 := sub_eq_zero.mpr he.symm
  refine ⟨A.reports w ρ hB hu hK hk hK Subset.rfl
    (continuous_snd.snd.sub continuous_snd.fst).continuousOn
    (fun p _ q _ hp hq => (h p hp).trans (h q hq).symm),?_,?_⟩
  · exact A.reports w ρ hB hu hK hk hK Subset.rfl (Edge.duration_cont s).continuousOn
      (by intro p _ q _ hp hq; simp [duration,h p hp,h q hq])
  · exact A.reports w ρ hB hu hK hk hK Subset.rfl (Edge.duration_cont s).abs.continuousOn
      (by intro p _ q _ hp hq; simp [duration,h p hp,h q hq])

theorem geometry (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)
    (hK : IsCompact K) (hk : ∀ p ∈ K, p.1 ≠ 0)
    (hP : IsCompact P) (hsub : P ⊆ K) (ha : ∀ p ∈ P, p.2.1 ≠ p.2.2) :
    A.Reports w ρ B P (fun p => exp (s+p.2.1)) ∧
    A.Reports w ρ B P (fun p => exp (s+p.2.2)) ∧
    A.Reports w ρ B P (Edge.expansion s) ∧ A.Reports w ρ B P (cosmological s) := by
  have hr (F : Parameters → ℝ) (hc : ContinuousOn F K) : A.Reports w ρ B P F :=
    A.reports w ρ hB hu hK hk hP hsub hc (fun _ _ q hq _ he => (ha q hq he).elim)
  exact ⟨hr _ (by fun_prop),hr _ (by fun_prop),hr _ (Edge.expansion_cont s hk),
    hr _ (continuousOn_const.mul ((Edge.expansion_cont s hk).pow 2))⟩

theorem vacuum_inference (w : Window u a) (ρ : TorusQuantum.Width)
    (hK : IsCompact K) (hk : ∀ p ∈ K, p.1 ≠ 0)
    (hP : IsCompact P) (hsub : P ⊆ K) (ha : ∀ p ∈ P, p.2.1 ≠ p.2.2) :
    A.Reports w ρ {vacuum} K (duration s) ∧
    A.Inference w ρ {vacuum} P (fun z => dist z.1 z.2) := by
  have hu : ∀ y ∈ ({vacuum} : Set Hilbert), ‖y‖ = 1 := by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact vacuum_unit
  exact ⟨(A.durations w ρ isCompact_singleton hu hK hk).2.1,
    A.ordered w ρ isCompact_singleton hu hK hk hP hsub ha⟩

#print axioms durations
#print axioms geometry
#print axioms vacuum_inference
end Apparatus

end ADM.Quantum.Osgood.Pair.Survey
