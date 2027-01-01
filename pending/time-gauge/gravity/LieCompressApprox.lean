import LieCompressCompare

/-! # Approximating arbitrary one-parameter unitary groups by Hermitian matrices -/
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


variable {U : ℝ → Op X}

theorem UnitaryGroup.sections (h : UnitaryGroup U) (b : HilbertBasis ℕ ℂ X)
    (x : X) {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ T →
      ‖evolve (place b (first n) (finitePart b n (secant U s))) t x - U t x‖ < δ := by
  let r := δ/(4*(T+1))
  have hr : 0 < r := by unfold r; positivity
  have he : 4*(T+1)*r = δ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨y,z,hy,hd⟩ := h.smooth x (show 0 < δ/4 by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (h.secant_limit hd) r hr] with s hs
  rw [dist_eq_norm,norm_sub_rev] at hs
  have hc := (isCompact_Icc (a:=-T) (b:=T)).image (h.strong y)
  filter_upwards [finitePart_compact b (secant U s) hc hr] with n hn t ht
  let A := place b (first n) (finitePart b n (secant U s))
  have hA : IsSelfAdjoint A :=
    place_hermitian b (first n) (finitePart_hermitian b n (h.secant_self s))
  have hu (u : ℝ) (hu : u ∈ Set.Icc (-T) T) :
      ‖U u z - Complex.I • A (U u y)‖ ≤ 2*r := by
    calc
      _ ≤ ‖U u z - Complex.I • secant U s (U u y)‖ +
          ‖Complex.I • secant U s (U u y) - Complex.I • A (U u y)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ r + r := by
        refine add_le_add ?_ ?_
        · rw [h.secant_commutes,← map_smul,← map_sub,unitary_norm (h.unit u)]
          exact hs.le
        rw [← smul_sub,norm_smul,Complex.norm_I,one_mul,norm_sub_rev]
        exact (hn _ ⟨u,hu,rfl⟩).le
      _ = _ := (two_mul _).symm
  have hm := (h.comparison hA hd hu t ht).trans
    (mul_le_mul_of_nonneg_left ht (by positivity))
  have h₁ : ‖evolve A t x-evolve A t y‖ < δ/4 := by
    rw [← map_sub,unitary_norm (evolve_unitary hA t),norm_sub_rev]
    exact hy
  have h₂ : ‖U t y - U t x‖ < δ/4 := by
    rw [← map_sub,unitary_norm (h.unit t)]
    exact hy
  change ‖evolve A t x - U t x‖ < δ
  linarith only [h₁,h₂,hm,hr,he,
    norm_sub_le_norm_sub_add_norm_sub (evolve A t x) (evolve A t y) (U t x),
    norm_sub_le_norm_sub_add_norm_sub (evolve A t y) (U t y) (U t x)]

/-- One central-difference step, time interval and matrix size for a finite
collection of groups and a finite collection of basis vectors. -/
theorem joint_sections (b : HilbertBasis ℕ ℂ X) {V : ι → ℝ → Op X}
    (hV : ∀ i, UnitaryGroup (V i)) {S : Set ι} (hS : S.Finite) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ s : ℝ, ∀ i ∈ S, ∀ j < k, ∀ t : ℝ, |t| ≤ k →
      ‖evolve (place b (first n) (finitePart b n (secant (V i) s))) t (b j) -
        V i t (b j)‖ < δ := by
  let P := fun (i : ι) (j : ℕ) s n => ∀ t : ℝ, |t| ≤ k →
    ‖evolve (place b (first n) (finitePart b n (secant (V i) s))) t (b j) -
      V i t (b j)‖ < δ
  have hK : {j | j < k}.Finite := Set.finite_Iio k
  have he : ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ i ∈ S, ∀ j < k, ∀ᶠ n in atTop, P i j s n :=
    (eventually_all_finite hS).mpr fun i _ => (eventually_all_finite hK).mpr fun j _ =>
      (hV i).sections b (b j) (Nat.cast_nonneg k) hδ
  obtain ⟨s,hs⟩ := he.exists
  have hm : ∀ᶠ n in atTop, ∀ i ∈ S, ∀ j < k, P i j s n :=
    (eventually_all_finite hS).mpr fun i hi => (eventually_all_finite hK).mpr (hs i hi)
  exact hm.mono fun _ hn => ⟨s,hn⟩

/-- Pick a growing test cutoff compatible with the given matrix size. -/
theorem slow_cutoff {P : ℕ → ℕ → Prop}
    (hP : ∀ k, ∀ᶠ n in atTop, P k n) (h₀ : ∀ n, P 0 n) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ n, P (k n) n := by
  classical
  let k := fun n => Nat.findGreatest (fun l => P l n) n
  refine ⟨k,tendsto_atTop.2 fun m => ?_,fun n => ?_⟩
  · filter_upwards [hP m,eventually_ge_atTop m] with n hn hmn
    exact Nat.le_findGreatest hmn hn
  exact Nat.findGreatest_spec (P:=fun l => P l n) (Nat.zero_le n) (h₀ n)

#print axioms UnitaryGroup.sections
#print axioms joint_sections
#print axioms slow_cutoff
end ADM.Quantum.LieCompress
