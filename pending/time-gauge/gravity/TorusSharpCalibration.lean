import TorusSharpMeanCriterion

/-! # Equivalent criteria using one joint measurement or every finite refinement -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet (Localized Initialized)
open Motion.Moving (Corresponds)
open Osgood (UniformZero Propagates)
variable {ψ : ℝ → ↥neutral} {γ : ℝ → Input} {F : ℝ → Detector}

open MeasureTheory
open AntiWick.Infinite (AllMode AllOcc law analyze diagonal_integrable)
open AntiWick.Infinite.Packet (husimi scaled scaled_measurable scaled_bound)
variable {α : Labels}

theorem slot_loss (hn : ∀ i, Summable (countWeight i x)) (hh : 0 < h)
    (α : Labels) (i : Fin 5) :
    moment i h (α (mode i)) x ≤ husimi x h (Husimi.loss α) := by
  have hi (j : Fin 5) : Valid j h x := by
    obtain ⟨q,p,hq,hp⟩ := graph_of_count hh (hn j)
    exact fun z => (Husimi.integrated hh.ne' hq hp z).1
  have he : (fun z => Husimi.loss α (Real.sqrt h • z) * ‖analyze AllMode x.val z‖^2) =
      fun z => ∑ j : Fin 5, husimiError j h (α (mode j)) x z := by
    funext z
    simp only [Husimi.loss,Finset.sum_mul,husimiError,Pi.smul_apply,Complex.real_smul]
  rw [husimi,he,integral_finset_sum Finset.univ (fun j _ => hi j _)]
  exact Finset.single_le_sum (f:=fun j => moment j h (α (mode j)) x)
    (fun _ _ => moment_nonneg _ _ _ _) (Finset.mem_univ i)

theorem joint_iff (q : Segment u a T ε γ) (hc : Corresponds w T ε γ)
    (hp : Localized (label β ρ γ 0) ψ) :
    SharpTracks T γ ρ (packetState β ρ w ψ) ↔
    NumberFinite ψ ∧ UniformZero (𝓝[>] 0) T (fun h t =>
      husimi (packetState β ρ w ψ h t) h (Husimi.loss (label β ρ γ t))) := by
  obtain ⟨_,_,hw⟩ := hc β ρ
  refine ⟨fun hs => ⟨tracks_number hs,hs.husimi_joint (hw ψ hp).1 β⟩,?_⟩
  rintro ⟨hf,hl⟩
  refine (mean_iff q hc hp).mpr ((exact_iff hp hf).mpr (tendsto_finset_sum _ ?_))
  intro i _
  apply count_limit hp.unit (fun h hh => hf h hh i)
  rw [Metric.tendsto_nhds]
  intro δ hd
  filter_upwards [self_mem_nhdsWithin,hl δ hd] with h hh he
  have ht := lt_of_abs_lt (he 0 q.zero)
  rw [← U_eq_packet β ρ w hh,Path.U_self,ContinuousLinearMap.one_apply] at ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (moment_nonneg _ _ _ _)]
  exact (slot_loss (hf h hh) hh _ i).trans_lt ht

theorem preparation_iff (q : Segment u a T ε γ) (hc : Corresponds w T ε γ)
    (hp : Localized (label β ρ γ 0) ψ) :
    NoExcess (label β ρ γ 0) ψ ↔
      OnGraph ρ (packetState β ρ w ψ) ∧ Refined w.pos ρ T γ (packetState β ρ w ψ) := by
  obtain ⟨_,_,hw⟩ := hc β ρ
  exact (mean_iff q hc hp).symm.trans (refined_iff q w.pos (hw ψ hp).1)
#print axioms slot_loss
#print axioms joint_iff
#print axioms preparation_iff

end ADM.Quantum.Sharp.Free
