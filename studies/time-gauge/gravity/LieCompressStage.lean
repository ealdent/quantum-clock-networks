import LieCompressPatch
import LieCompressSlots

/-! # One stage acting on fixed vectors with an explicit error bound -/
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

variable {n : ℕ} {H : Type} [Fintype H]

/-- At each stage all generators annihilate the same infinite tail. -/
def FiniteSupport (b : HilbertBasis ℕ ℂ X) (R : ι → Op X) :=
  ∃ m : ℕ, ∀ i k, m ≤ k → R i (b k) = 0

theorem finite_place [DecidableEq H] (b : HilbertBasis ℕ ℂ X) (R : ι → Mat (Fin n ⊕ H)) :
    FiniteSupport b (fun i => place b (slots n H) (R i)) := by
  refine ⟨n + Fintype.card H,?_⟩
  intro i k hk
  have ha : adjoint (synthesis b (slots n H)) (b k) = 0 := by
    ext j
    have h : slots n H j ≠ k := by
      cases j with
      | inl u => change u.val ≠ k;omega
      | inr v =>
        change n + (Fintype.equivFin H v).val ≠ k
        have hv := (Fintype.equivFin H v).isLt
        omega
    rw [synthesis_adjoint,orthonormal_iff_ite.mp b.orthonormal,if_neg h]
    rfl
  change place b (slots n H) (R i) (b k) = 0
  rw [place,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ha,map_zero,map_zero]

def bound (b : HilbertBasis ℕ ℂ X) (n : ℕ) (e : ℝ) (x : X) :=
  2*‖x - projection b n x‖ + 2*e*‖projection b n x‖

theorem bound_tendsto (b : HilbertBasis ℕ ℂ X) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (x : X) :
    Tendsto (fun n => bound b n (e n) x) atTop (𝓝 0) := by
  have h := projection_tendsto b x
  have h' := (((tendsto_const_nhds (x:=x)).sub h).norm.const_mul (2:ℝ)).add
    ((he.const_mul 2).mul h.norm)
  simpa only [sub_self,norm_zero,mul_zero,zero_mul,add_zero,bound] using h'

theorem compare_unitaries (b : HilbertBasis ℕ ℂ X) {U W : Op X}
    (hU : U ∈ unitary (Op X)) (hW : W ∈ unitary (Op X)) {e : ℝ}
    (h : ∀ x : Vec (Fin n), ‖U (synthesis b (first n) x) - W (synthesis b (first n) x)‖ ≤
      2*e*‖x‖) (x : X) :
    ‖U x - W x‖ ≤ bound b n e x := by
  let y := projection b n x
  have hy : ‖U y - W y‖ ≤ 2*e*‖y‖ := by
    unfold y
    rw [projection,ContinuousLinearMap.comp_apply,synthesis_norm]
    exact h _
  have h₁ : ‖U x - U y‖ = ‖x-y‖ := by rw [← map_sub,unitary_norm hU]
  have h₂ : ‖W y - W x‖ = ‖x-y‖ := by rw [norm_sub_rev,← map_sub,unitary_norm hW]
  change _ ≤ 2*‖x-y‖ + 2*e*‖y‖
  linarith only [h₁,h₂,hy,norm_sub_le_norm_sub_add_norm_sub (U x) (U y) (W x),
    norm_sub_le_norm_sub_add_norm_sub (U y) (W y) (W x)]

def baseline (b : HilbertBasis ℕ ℂ X) (B : ι → Mat (Fin n)) (i : ι) : Op X :=
  place b (first n) (B i)

/-- The target entry table on the basis need not define a bounded operator. -/
theorem stage (b : HilbertBasis ℕ ℂ X) (s : Set ι) [Fintype s]
    {F : List ι → Mat ℕ} (hF : RealData F) {B : ι → Mat (Fin n)}
    (hB : ∀ i, (B i).IsHermitian) {e : ℝ} (he : 0 < e) (he' : e < 1) :
    ∃ R : ι → Op X, FiniteSupport b R ∧ (∀ i, IsSelfAdjoint (R i)) ∧
      (∀ q : Bracket s, q.degree ≤ n → ∀ i j : Fin n,
        ⟪b i.val,(q.rename Subtype.val).operator R (b j.val)⟫_ℂ =
          (q.rename Subtype.val).expand F i.val j.val) ∧
      ∀ a : List (ι × ℝ), ∀ x : X, ‖pulses R a x - pulses (baseline b B) a x‖ ≤ bound b n e x := by
  classical
  let restrict := fun P : Mat ℕ => P.submatrix (Fin.val : Fin n → ℕ) (Fin.val : Fin n → ℕ)
  have hr : RealData (fun w => restrict (F w)) := by
    constructor
    · rw [hF.empty];rfl
    intro w
    rw [hF.reverse]
    rfl
  obtain ⟨A,ha,hq,hc⟩ := patch s n hr hB he he'
  let H := Hidden s (Fin n) n
  let R := fun i => place b (slots n H) (A i)
  have hu (i) : IsSelfAdjoint (R i) := place_hermitian _ _ (ha i)
  refine ⟨R,finite_place b A,hu,?_,?_⟩
  · intro q hd i j
    have hh := hq q hd
    rw [Bracket.expand_map _ restrict (fun _ _ => rfl) F] at hh
    change ⟪b (slots n H (.inl i)),(q.rename Subtype.val).operator R
      (b (slots n H (.inl j)))⟫_ℂ = _
    unfold R
    rw [place_eval,place_entry,← low_entry ((q.rename Subtype.val).eval A) i j,hh]
    rfl
  intro a x
  have hv (i) : IsSelfAdjoint (baseline b B i) := place_hermitian _ _ (hB i)
  exact compare_unitaries b (pulses_unitary hu a) (pulses_unitary hv a) (low_pulses b hc a) x

#print axioms FiniteSupport
#print axioms finite_place
#print axioms bound
#print axioms bound_tendsto
#print axioms compare_unitaries
#print axioms baseline
#print axioms stage
end ADM.Quantum.LieCompress
