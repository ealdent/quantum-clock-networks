import LieCompressStage

/-! # Countable diagonalization on one fixed, separable Hilbert space -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open scoped InnerProductSpace Matrix.Norms.L2Operator Topology
open Filter
open ContinuousLinearMap (adjoint adjoint_inner_right adjoint_inner_left)
open NormedSpace (exp)

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {I : Type} [Fintype I] [DecidableEq I] {ι : Type}

/-- Exact eventual equality on each fixed basis pair, alongside strong
agreement with the comparison controls, uniformly over finite pulse lists. -/
structure Matches (b : HilbertBasis ℕ ℂ X) (T : Bracket ι → Mat ℕ)
    (U R : ℕ → ι → Op X) : Prop where
  finite : ∀ n, FiniteSupport b (R n)
  hermitian : ∀ n i, IsSelfAdjoint (R n i)
  entries : ∀ q : Bracket ι, ∀ i j : ℕ, ∀ᶠ n in atTop,
    ⟪b i,q.operator (R n) (b j)⟫_ℂ = T q i j
  uniform : ∀ x : X, ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ a : List (ι × ℝ),
    ‖pulses (R n) a x - pulses (U n) a x‖ < δ

variable {b : HilbertBasis ℕ ℂ X} {T : Bracket ι → Mat ℕ} {U R : ℕ → ι → Op X}

/-- The equality is simultaneous on every fixed pair of finite test
spaces and includes arbitrary complex superpositions therein. -/
theorem Matches.tests (h : Matches b T U R) (q : Bracket ι) (K L : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ x y : ℕ → ℂ,
      ⟪∑ i ∈ K, x i • b i,q.operator (R n) (∑ j ∈ L, y j • b j)⟫_ℂ =
      ∑ i ∈ K, ∑ j ∈ L, conj (x i) * (y j * T q i j) := by
  have H : ∀ᶠ n in atTop, ∀ i ∈ K, ∀ j ∈ L, ⟪b i,q.operator (R n) (b j)⟫_ℂ = T q i j :=
    (eventually_all_finite K.finite_toSet).mpr fun i _ =>
      (eventually_all_finite L.finite_toSet).mpr fun j _ => h.entries q i j
  filter_upwards [H] with n hn x y
  rw [map_sum,sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul,inner_smul_left,inner_smul_right,hn i hi j hj]

/-- Every existing strong pulse limit transfers, even for a pulse list
whose length, times and generator labels vary with the regulator. -/
theorem Matches.transfer (h : Matches b T U R) (a : ℕ → List (ι × ℝ)) (x y : X)
    (hu : Tendsto (fun n => pulses (U n) (a n) x) atTop (𝓝 y)) :
    Tendsto (fun n => pulses (R n) (a n) x) atTop (𝓝 y) := by
  apply hu.congr_dist
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [h.uniform x δ hδ] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm,dist_eq_norm]
  exact hn (a n)

theorem Matches.transfer_flow (h : Matches b T U R) (i : ι) (t : ℝ) (x y : X)
    (hu : Tendsto (fun n => evolve (U n i) t x) atTop (𝓝 y)) :
    Tendsto (fun n => evolve (R n i) t x) atTop (𝓝 y) := by
  simpa only [pulses,mul_one] using h.transfer (fun _ => [(i,t)]) x y
    (by simpa only [pulses,mul_one] using hu)

/-- All stages use the same coordinate basis. Both the generator alphabet
and the test basis may be countably infinite. -/
theorem diagonal [Countable ι] (b : HilbertBasis ℕ ℂ X)
    (hT : Compatible Set.univ T) (B : ∀ n, ι → Mat (Fin n))
    (hB : ∀ n i, (B n i).IsHermitian) :
    ∃ R : ℕ → ι → Op X, Matches b T (fun n => baseline b (B n)) R := by
  classical
  obtain ⟨F,hF,ht⟩ := hT.extend
  obtain ⟨f,hf⟩ := exists_injective_nat ι
  let s := fun n : ℕ => {i | f i < n}
  letI inst (n : ℕ) : Fintype (s n) := Fintype.ofInjective
    (fun i : s n => (⟨f i.val,i.property⟩ : Fin n))
    (fun i j h => Subtype.ext (hf (congrArg Fin.val h)))
  have hs (i) : ∀ᶠ n in atTop, i ∈ s n := eventually_gt_atTop (f i)
  let e := fun n : ℕ => ((n:ℝ)+2)⁻¹
  have he (n) : 0 < e n := by unfold e;positivity
  have he' (n) : e n < 1 := by
    unfold e
    exact inv_lt_one_of_one_lt₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have hlim : Tendsto e atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n : ℕ => show (n:ℝ) ≤ (n:ℝ)+2 by linarith) tendsto_natCast_atTop_atTop)
  choose R hfin ha hq hp using fun n => stage b (s n) hF (hB n) (he n) (he' n)
  refine ⟨R,hfin,ha,?_,?_⟩
  · intro q i j
    filter_upwards [q.exhaust s hs,eventually_ge_atTop q.degree,
      eventually_gt_atTop i,eventually_gt_atTop j] with n hn hd hi hj
    obtain ⟨p,hp⟩ := hn
    have hu := hq n p (by rwa [← p.rename_degree Subtype.val,hp]) ⟨i,hi⟩ ⟨j,hj⟩
    rw [hp,ht q (Set.mem_univ _)] at hu
    exact hu
  intro x δ hδ
  filter_upwards [(bound_tendsto b hlim x).eventually (gt_mem_nhds hδ)] with n hn a
  exact (hp n a x).trans_lt hn

#print axioms Matches
#print axioms Matches.tests
#print axioms Matches.transfer
#print axioms Matches.transfer_flow
#print axioms diagonal
end ADM.Quantum.LieCompress
