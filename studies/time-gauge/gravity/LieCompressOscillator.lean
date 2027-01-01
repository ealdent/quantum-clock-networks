import LieCompressVacuum
import LieCompressCost

/-! # Exact canonical brackets and every ordered quadratic moment, together -/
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

namespace Oscillator

private theorem zero_eval (E : Type) [Fintype E] (q : Bracket Bool) :
    q.eval (fun _ => (0 : Mat E)) = 0 := by
  induction q with
  | gen _ => rfl
  | comm x y hx hy => rw [Bracket.eval,hx,hy,sub_self]

/-- Whole first block, with one common reflection for both quadratures. -/
theorem finite_pair (E : Type) [Fintype E] [DecidableEq E] {d : ℕ} (hd : 0 < d)
    {e : ℝ} (he : 0 < e) (he' : e < 1) :
    ∃ A : Bool → Mat (E ⊕ Level d × E), (∀ i, (A i).IsHermitian) ∧
      (∀ q : Bracket Bool, q.degree ≤ d →
        compress (low E (Level d × E)) (q.eval A) = signal q • (1 : Mat E)) ∧
      (∀ i j, compress (low E (Level d × E)) (A i * A j) = covariance i j • (1 : Mat E)) ∧
      ∀ a : List (Bool × ℝ), ‖drive A a * low E (Level d × E) -
        low E (Level d × E) * drive (fun _ => (0 : Mat E)) a‖ ≤ 2*e := by
  let c := Real.sqrt (1-e^2)
  have hc : c^2 + e^2 = 1 := by
    unfold c
    rw [Real.sq_sqrt (by nlinarith only [he,he'])]
    ring
  have h₁ : c ≠ 1 := by intro k;rw [k] at hc;nlinarith only [hc,sq_pos_of_pos he]
  have hV := vacuum_iso E d
  obtain ⟨S,hS,hs,hx⟩ := swap_low hV hc h₁
  refine ⟨fun i => blend S 0 (block E d e i),
    fun i => blend_hermitian hS isHermitian_zero (block_hermitian _ _ _ i),?_,?_,?_⟩
  · intro q hq
    rw [blend_eval hs (fun _ => (0 : Mat E)) (block E d e),blend_low hS hx,zero_eval,
      smul_zero,zero_add,block_bracket _ he q hq]
  · intro i j
    rw [← blend_mul hs,blend_low hS hx,Matrix.zero_mul,smul_zero,zero_add,block_pair _ he i j hd]
  intro a
  rw [drive_blend hs (fun _ => (0 : Mat E)) (block E d e)]
  exact blend_bound hS hs hx hV he
    (unitary.mem_iff.mp (drive_unitary (fun _ => isHermitian_zero) a)).1
    (unitary.mem_iff.mp (drive_unitary (block_hermitian E d e) a)).1

theorem stage_pair (b : HilbertBasis ℕ ℂ X) (n : ℕ)
    {e : ℝ} (he : 0 < e) (he' : e < 1) :
    ∃ R : Bool → Op X, FiniteSupport b R ∧ (∀ i, IsSelfAdjoint (R i)) ∧
      (∀ q : Bracket Bool, q.degree ≤ n → ∀ i j : Fin n,
        ⟪b i.val,q.operator R (b j.val)⟫_ℂ = canonical q i.val j.val) ∧
      (∀ a c, ∀ i j : Fin n,
        ⟪R a (b i.val),R c (b j.val)⟫_ℂ = if i = j then covariance a c else 0) ∧
      ∀ a : List (Bool × ℝ), ∀ x : X, ‖pulses R a x - x‖ ≤ bound b n e x := by
  obtain ⟨A,ha,hq,hp,hc⟩ := finite_pair (Fin n) (Nat.succ_pos n) he he'
  let H := Level (n+1) × Fin n
  let R := fun i => place b (slots n H) (A i)
  have hu (i) : IsSelfAdjoint (R i) := place_hermitian _ _ (ha i)
  refine ⟨R,finite_place b A,hu,?_,?_,?_⟩
  · intro q hd i j
    change ⟪b (slots n H (.inl i)),q.operator R (b (slots n H (.inl j)))⟫_ℂ = _
    unfold R
    rw [place_eval,place_entry,← low_entry (q.eval A) i j,hq q (by omega),canonical_scalar]
    simp [Matrix.one_apply,Fin.ext_iff]
  · intro a c i j
    have hmul : ⟪R a (b i.val),R c (b j.val)⟫_ℂ =
        ⟪b i.val,(R a * R c) (b j.val)⟫_ℂ := by
      rw [ContinuousLinearMap.mul_apply,← adjoint_inner_left (R a),(hu a).adjoint_eq]
    rw [hmul]
    change ⟪b (slots n H (.inl i)),(R a * R c) (b (slots n H (.inl j)))⟫_ℂ = _
    unfold R
    rw [← place_mul,place_entry,← low_entry (A a * A c) i j,hp]
    simp [Matrix.one_apply]
  intro a x
  let B := fun _ : Bool => (0 : Mat (Fin n))
  have hz : (fun i => place b (first n) (B i)) = (fun _ => (0 : Op X)) := by
    funext i
    ext y
    simp [B,place]
  have hv (i) : IsSelfAdjoint (place b (first n) (B i)) :=
    place_hermitian _ _ isHermitian_zero
  have hh := compare_unitaries b (pulses_unitary hu a) (pulses_unitary hv a) (low_pulses b hc a) x
  rw [hz,zero_pulses,ContinuousLinearMap.one_apply] at hh
  exact hh

/-- The images of each fixed finite test space have exactly the vacuum
Gram matrix, including both diagonal and mixed products, eventually. -/
def VacuumGram (b : HilbertBasis ℕ ℂ X) (R : ℕ → Bool → Op X) : Prop :=
  ∀ i j, ∀ᶠ n in atTop, ∀ a c,
    ⟪R n a (b i),R n c (b j)⟫_ℂ = if i = j then covariance a c else 0

theorem bounded_second_moments (b : HilbertBasis ℕ ℂ X) :
    ∃ R : ℕ → Bool → Op X, Matches b canonical (fun _ _ => 0) R ∧ VacuumGram b R := by
  let e := fun n : ℕ => ((n:ℝ)+2)⁻¹
  have he (n) : 0 < e n := by unfold e;positivity
  have he' (n) : e n < 1 := by
    unfold e
    exact inv_lt_one_of_one_lt₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have hlim : Tendsto e atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n : ℕ => show (n:ℝ) ≤ (n:ℝ)+2 by linarith) tendsto_natCast_atTop_atTop)
  choose R hfin ha hq hp hc using fun n => stage_pair b n (he n) (he' n)
  refine ⟨R,⟨hfin,ha,?_,?_⟩,?_⟩
  · intro q i j
    filter_upwards [eventually_ge_atTop q.degree,eventually_gt_atTop i,eventually_gt_atTop j]
      with n hd hi hj
    exact hq n q hd ⟨i,hi⟩ ⟨j,hj⟩
  · intro x δ hδ
    filter_upwards [(bound_tendsto b hlim x).eventually (gt_mem_nhds hδ)] with n hn a
    rw [zero_pulses,ContinuousLinearMap.one_apply]
    exact (hc n a x).trans_lt hn
  intro i j
  filter_upwards [eventually_gt_atTop i,eventually_gt_atTop j] with n hi hj a c
  simpa only [Fin.ext_iff] using hp n a c ⟨i,hi⟩ ⟨j,hj⟩

#print axioms finite_pair
#print axioms stage_pair
#print axioms VacuumGram
#print axioms bounded_second_moments
end Oscillator
end ADM.Quantum.LieCompress
