import LieCompressOscillator
import LieCompressFixed

/-! # Positive quadratic forms on fixed tests can miss all limiting dynamics -/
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


variable {b : HilbertBasis ℕ ℂ X} {T : Bracket ι → Mat ℕ} {R : ℕ → ι → Op X}

/-- The same argument gives weak convergence to zero of every bounded
sequence of bracket images, even for inputs that depend on the cutoff. -/
theorem Matches.weak_zero (h : Matches b T (fun _ _ => 0) R) (q : Bracket ι)
    (x : ℕ → X) {M : ℝ} (hm : ∀ᶠ n in atTop, ‖q.operator (R n) (x n)‖ ≤ M) (y : X) :
    Tendsto (fun n => ⟪y,q.operator (R n) (x n)⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨u,hu,hn⟩ := h.recovery y
  have he : Tendsto (fun n => ‖y-u n‖*M) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=y)).sub hu).norm.mul_const M
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [hm,he.eventually (gt_mem_nhds hδ)] with n hM hd
  have hk := norm_inner_le_norm (𝕜:=ℂ) (y-u n) (q.operator (R n) (x n))
  rw [inner_sub_left,orthogonal_bracket (h.hermitian n) (hn n),sub_zero] at hk
  rw [dist_zero_right]
  exact (hk.trans (mul_le_mul_of_nonneg_left hM (norm_nonneg _))).trans_lt hd

namespace Oscillator
variable {A : ℕ → Bool → Op X}

omit [CompleteSpace X] in
/-- Simultaneous for all pairs of complex test superpositions on a fixed
finite set, including the two variances and the imaginary mixed product. -/
theorem VacuumGram.tests (h : VacuumGram b A) (s : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ (a c : Bool) (u v : ℕ → ℂ),
      ⟪A n a (∑ i ∈ s, u i • b i),A n c (∑ j ∈ s, v j • b j)⟫_ℂ =
        covariance a c * ⟪∑ i ∈ s, u i • b i,∑ j ∈ s, v j • b j⟫_ℂ := by
  have he : ∀ᶠ n in atTop, ∀ i ∈ s, ∀ j ∈ s, ∀ a c,
      ⟪A n a (b i),A n c (b j)⟫_ℂ = if i = j then covariance a c else 0 :=
    (eventually_all_finite s.finite_toSet).mpr fun i _ =>
      (eventually_all_finite s.finite_toSet).mpr fun j _ => h i j
  filter_upwards [he] with n hn a c u v
  rw [map_sum,map_sum,sum_inner,sum_inner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum,inner_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul,map_smul,inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,
    hn i hi j hj,orthonormal_iff_ite.mp b.orthonormal]
  split <;> ring

omit [CompleteSpace X] in
theorem VacuumGram.component (h : VacuumGram b A) (s : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ (a : Bool) (u : ℕ → ℂ),
      ‖A n a (∑ i ∈ s, u i • b i)‖^2 = ‖∑ i ∈ s, u i • b i‖^2 / 2 := by
  filter_upwards [h.tests s] with n hn a u
  have hh := hn a a u u
  rw [covariance_table,if_pos rfl,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hh
  apply Complex.ofReal_injective
  push_cast
  change _ = (‖∑ i ∈ s, u i • b i‖:ℂ)^2 / 2
  exact hh.trans (by change (1/2:ℂ) * (‖∑ i ∈ s, u i • b i‖:ℂ)^2 = _;ring)

/-- On the dense space of finite tests the first images go weakly to zero
against arbitrary vectors. Their norms do not go to zero for a nonzero input. -/
theorem weak_images (h : Matches b canonical (fun _ _ => 0) A) (hg : VacuumGram b A)
    (s : Finset ℕ) (a : Bool) (u : ℕ → ℂ) (y : X) :
    Tendsto (fun n => ⟪y,A n a (∑ i ∈ s, u i • b i)⟫_ℂ) atTop (𝓝 0) := by
  let x := ∑ i ∈ s, u i • b i
  refine h.weak_zero (.gen a) (fun _ => x) (M:=‖x‖) ?_ y
  filter_upwards [hg.component s] with n hn
  have he : ‖A n a x‖^2 = ‖x‖^2 / 2 := hn a u
  change ‖A n a x‖ ≤ ‖x‖
  nlinarith only [he,norm_nonneg x,sq_nonneg ‖x‖]

/-- Sum of the two positive forms. -/
def energy (A : Bool → Op X) (x : X) : ℝ := ‖A false x‖^2 + ‖A true x‖^2

omit [CompleteSpace X] in
theorem energy_nonneg (A : Bool → Op X) (x : X) : 0 ≤ energy A x := by
  unfold energy
  positivity

omit [CompleteSpace X] in
theorem VacuumGram.total (h : VacuumGram b A) (s : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ u : ℕ → ℂ,
      energy (A n) (∑ i ∈ s, u i • b i) = ‖∑ i ∈ s, u i • b i‖^2 := by
  filter_upwards [h.component s] with n hn u
  rw [energy,hn,hn,add_halves]

theorem energy_recovery (h : Matches b canonical (fun _ _ => 0) A) (x : X) :
    ∃ y : ℕ → X, Tendsto y atTop (𝓝 x) ∧ ∀ n, energy (A n) (y n) = 0 := by
  obtain ⟨y,hy,hz⟩ := h.recovery x
  exact ⟨y,hy,fun n => by simp [energy,hz]⟩

/-- The commutator itself escapes to infinite norm on each basis vector,
regardless of how the prescribed moments are realized. -/
theorem commutator_diverges (h : Matches b canonical (fun _ _ => 0) A) (j : ℕ) :
    Tendsto (fun n => ‖(A n false * A n true - A n true * A n false) (b j)‖)
      atTop atTop := by
  exact h.divergent (q:=central) (i:=j) (j:=j) (by simp [canonical_central])

#print axioms Matches.weak_zero
#print axioms VacuumGram.tests
#print axioms VacuumGram.component
#print axioms weak_images
#print axioms energy
#print axioms energy_nonneg
#print axioms VacuumGram.total
#print axioms energy_recovery
#print axioms commutator_diverges
end Oscillator
end ADM.Quantum.LieCompress
