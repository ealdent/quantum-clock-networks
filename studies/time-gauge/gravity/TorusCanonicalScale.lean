import TorusCanonicalBase
import TorusGravitonSequenceDense

/-! # A diagonal uniform over auxiliary parameters and compact sets of vectors. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TopologicalSpace
theorem physical_countable : SecondCountableTopology ↥neutral := by
  letI hSpace : SeparableSpace Space := by
    apply isSeparable_univ_iff.mp
    have h := ((Set.countable_range (AntiWick.basis AllMode)).isSeparable.span (R:=ℂ)).closure
    have hc : closure (↑(Submodule.span ℂ (Set.range (AntiWick.basis AllMode))) : Set Space) =
        Set.univ := by
      change (↑(Submodule.span ℂ (Set.range (AntiWick.basis AllMode))).topologicalClosure :
        Set Space) = Set.univ
      rw [(AntiWick.basis AllMode).dense_span]
      rfl
    exact hc ▸ h
  letI : SecondCountableTopology Space := UniformSpace.secondCountable_of_separable Space
  letI : SecondCountableTopology ↥neutral := by
    exact Topology.IsEmbedding.secondCountableTopology (f:=fun x : ↥neutral => (x.val : Space)) Topology.IsEmbedding.subtypeVal
  assumption

/-- One diagonal, chosen without specifying the input, compact set, or
subsequent observable. The parameter space I need not be separable. -/
theorem chooseScale {I X : Type} [PseudoMetricSpace X] [SecondCountableTopology X] [Nonempty X]
    (E : ℕ → ℝ → I → X → ℝ)
    (hl : ∀ n h i x y, E n h i x ≤ E n h i y + 2 * dist x y)
    (hp : ∀ n x, ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i, E n h i x < ε) :
    ∃ N : ℝ → ℕ, Tendsto N (𝓝[>] (0 : ℝ)) atTop ∧
      ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i, ∀ x ∈ K, E (N h) h i x < ε := by
  obtain ⟨v,hv⟩ := exists_dense_seq X
  let b := fun n : ℕ => 1/((n:ℝ)+1)
  have ha := Pair.Sequence.diagonal (fun h n => ∀ j ∈ Finset.range n, ∀ i, E n h i (v j) < b n)
    (fun n => (eventually_all_finset _).mpr fun j _ => hp n (v j) _ (by unfold b; positivity))

  obtain ⟨N,hN,hNN⟩ := ha
  refine ⟨N,hN,fun K hK ε he => ?_⟩
  have hb : Tendsto (fun h => b (N h)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hN
  have hx : ∀ x, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, E (N h) h i x < ε/2 := by
    intro x
    obtain ⟨j,hj⟩ := hv.exists_dist_lt x (show 0 < ε/8 by positivity)
    filter_upwards [hb.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),
      hNN,hN.eventually (eventually_gt_atTop j)] with h h1 h2 h3 i
    exact (hl _ _ i x (v j)).trans_lt (by
      linarith only [hj,h1,h2 j (Finset.mem_range.mpr h3) i])
  obtain ⟨S,_,hS,hcov⟩ := hK.finite_cover_balls (show 0 < ε/4 by positivity)
  filter_upwards [(eventually_all_finite hS).mpr fun x _ => hx x] with h hh i x hxy
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hcov hxy)
  exact (hl _ _ i x y).trans_lt (by linarith only [hh y hy i,Metric.mem_ball.mp hd])

#print axioms physical_countable
#print axioms chooseScale

end ADM.Quantum.Osgood.Quadratic.Canonical
