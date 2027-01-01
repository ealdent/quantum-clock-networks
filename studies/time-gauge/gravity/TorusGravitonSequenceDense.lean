import TorusGravitonSequenceFixed

/-! # A countable net of launch vectors and stability of joint amplitudes -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End)
open Sample (Hilbert signal)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {v w x y : Hilbert} {M : End}
  {a b d δ ε t s h T : ℝ} {n : ℕ}

variable {K : ℝ → End} {U : ℝ → ℝ → Motion}

open AntiWick.Infinite (AllMode Space vacuum vacuum_unit)
open TopologicalSpace

/-- Countability of the lattice labels and the occupation basis give
separability on the full physical sphere, including infinite excitations. -/
theorem launch_net :
    ∃ v : ℕ → Hilbert, (∀ i, ‖v i‖ = 1) ∧
      ∀ x : Hilbert, ‖x‖ = 1 → ∀ r : ℝ, 0 < r → ∃ i, ‖x - v i‖ < r := by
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
  letI : SecondCountableTopology Hilbert := by
    change SecondCountableTopology {x : Space // x ∈ AntiWick.Infinite.neutral}
    exact Topology.IsEmbedding.secondCountableTopology (f:=fun x : Hilbert => (x.val : Space)) Topology.IsEmbedding.subtypeVal
  let sphere := {x : Hilbert // ‖x‖ = 1}
  letI hSphere : Nonempty sphere := ⟨⟨vacuum,vacuum_unit⟩⟩
  letI : SecondCountableTopology sphere := by
    exact Topology.IsEmbedding.secondCountableTopology (f:=fun x : sphere => (x.val : Hilbert)) Topology.IsEmbedding.subtypeVal
  obtain ⟨u,hu⟩ := exists_dense_seq sphere
  refine ⟨fun i => (u i).val,fun i => (u i).property,fun x hx r hr => ?_⟩
  obtain ⟨i,hi⟩ := hu.exists_dist_lt ⟨x,hx⟩ hr
  exact ⟨i,by rw [← dist_eq_norm]; exact hi⟩

namespace Instrument
variable {P : Instrument ι}

/-- A direct-sum isometry costs at most twice the distance between
launch states, independent of the number of interventions. -/
theorem close_trivial (P : Instrument ι) (x : Hilbert) : P.Close x (2*‖x‖) := by
  have h : ∑ i, ‖-(P.amp i • x)‖^2 ≤ ‖x‖^2 := by
    simp_rw [norm_neg,norm_smul,mul_pow,← Finset.sum_mul,P.unit,one_mul]
    exact le_rfl
  rw [show 2*‖x‖ = ‖x‖+‖x‖ by ring]
  unfold Close
  simp only [sub_eq_add_neg]
  exact minkowski (f:=fun i => P.op i x) (g:=fun i => -(P.amp i • x))
    (norm_nonneg _) (norm_nonneg _) (P.norm_sum x).le h

theorem Close.transfer (hp : P.Close y a) (ha : 0 ≤ a) (x : Hilbert) :
    P.Close x (a+2*‖x-y‖) := by
  have he (i : ι) : P.op i x - P.amp i • x =
      (P.op i y - P.amp i • y) + (P.op i (x-y) - P.amp i • (x-y)) := by
    rw [map_sub,smul_sub]
    abel
  unfold Close
  simp_rw [he]
  exact minkowski (f:=fun i => P.op i y - P.amp i • y)
    (g:=fun i => P.op i (x-y) - P.amp i • (x-y)) ha (by positivity)
    hp (P.close_trivial (x-y))

theorem Close.weaken (hp : P.Close x a) (ha : 0 ≤ a) (hl : a ≤ b) : P.Close x b :=
  le_trans hp (pow_le_pow_left₀ ha hl 2)

end Instrument

/-- A single diagonal choice, bounded above by the reference resolution.
No monotonicity in the number of probes is required. -/
theorem diagonal (P : ℝ → ℕ → Prop) (hp : ∀ n, ∀ᶠ h in 𝓝[>] (0:ℝ), P h n) :
    ∃ N : ℝ → ℕ, Tendsto N (𝓝[>] (0:ℝ)) atTop ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), P h (N h) := by
  classical
  refine ⟨fun h => Nat.findGreatest (P h) (Sample.resolution h),tendsto_atTop.2 ?_,?_⟩
  · intro n
    filter_upwards [hp n,Sample.resolution_limit.eventually (eventually_ge_atTop n)]
      with h hh he
    exact Nat.le_findGreatest he hh
  · filter_upwards [hp 0] with h hh
    exact Nat.findGreatest_spec (Nat.zero_le _) hh

#print axioms launch_net
#print axioms Instrument.Close.transfer
#print axioms diagonal

end ADM.Quantum.Osgood.Pair.Sequence
