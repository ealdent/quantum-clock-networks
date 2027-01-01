import LieCompressFlow

/-! # One finite family for all brackets and all finite control sequences -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open Filter
open scoped Matrix.Norms.L2Operator

section
variable {I E H ι : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    [Fintype H] [DecidableEq H]

/-- The pulse list is written in matrix product order. -/
def drive (A : ι → Mat I) : List (ι × ℝ) → Mat I
  | [] => 1
  | (i,t)::w => flow (A i) t * drive A w

theorem drive_unitary {A : ι → Mat I} (hA : ∀ i, (A i).IsHermitian) (w : List (ι × ℝ)) :
    drive A w ∈ unitary (Mat I) := by
  induction w with
  | nil => exact (unitary (Mat I)).one_mem
  | cons z w ih => exact (unitary _).mul_mem (flow_unitary (hA z.1) z.2) ih

theorem drive_blend {S : Mat (E ⊕ H)} (hs : S*S = 1) (B : ι → Mat E) (A : ι → Mat H)
    (w : List (ι × ℝ)) :
    drive (fun i => blend S (B i) (A i)) w = blend S (drive B w) (drive A w) := by
  induction w with
  | nil => exact (map_one (factory hs)).symm
  | cons z w ih =>
    rcases z with ⟨i,t⟩
    rw [drive,drive,drive,flow_blend hs,ih,blend_mul hs]

/-- The low coordinates are fixed once for all observables and all pulses. -/
structure Realizes (d : ℕ) (T : Bracket ι → Mat E) (B : ι → Mat E) (e : ℝ)
    (R : ι → Mat (E ⊕ H)) : Prop where
  hermitian : ∀ i, (R i).IsHermitian
  moments : ∀ q : Bracket ι, q.degree ≤ d → compress (low E H) (q.eval R) = T q
  evolution : ∀ i t, ‖flow (R i) t * low E H - low E H * flow (B i) t‖ ≤ 2*e
  controls : ∀ a : List (ι × ℝ), ‖drive R a * low E H - low E H * drive B a‖ ≤ 2*e

theorem Realizes.relations {d : ℕ} {T : Bracket ι → Mat E} {B : ι → Mat E} {e : ℝ}
    {R : ι → Mat (E ⊕ H)} (h : Realizes d T B e R) :
    Compatible (through ι d) T :=
  compatible_compression h.hermitian _ h.moments

end

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
  {T : Bracket ι → Mat E} {d : ℕ} {B : ι → Mat E} {e : ℝ}

/-- Every sufficiently high scale works. The two square blocks may have
unrelated dynamics. The reflection is the same for all generators. -/
theorem Compatible.with_dynamics (h : Compatible (through ι d) T)
    (hB : ∀ i, (B i).IsHermitian) (he : 0 < e) (he' : e < 1) :
    ∀ᶠ r : ℝ in atTop, ∃ S : Mat (E ⊕ Hidden ι E d),
      S.IsHermitian ∧ S*S = 1 ∧
      Realizes d T B e (fun i => blend S (B i) (high E d r i)) := by
  let c := Real.sqrt (1-e^2)
  have hc : c^2 + e^2 = 1 := by
    unfold c
    rw [Real.sq_sqrt (by nlinarith only [he,he'])]
    ring
  have h₁ : c ≠ 1 := by intro k;rw [k] at hc;nlinarith only [hc,sq_pos_of_pos he]
  obtain ⟨F,hF,hT⟩ := h.extend
  obtain ⟨G,hG,hcorr⟩ := hF.correct hB (c^2) (sq_pos_of_pos he).ne'
  filter_upwards [hidden_lie d hG] with r hr
  obtain ⟨V,hV,hq⟩ := hr
  obtain ⟨S,hS,hs,hx⟩ := swap_low hV hc h₁
  have ha (i : ι) := high_hermitian E d r i
  refine ⟨S,hS,hs,fun i => blend_hermitian hS (hB i) (ha i),?_,
    fun i t => flow_bound hS hs hx hV he (hB i) (ha i) t,?_⟩
  · intro q hd
    rw [blend_eval hs,blend_low hS hx,hq q hd,hcorr q,hT q hd]
  intro a
  rw [drive_blend hs]
  exact blend_bound hS hs hx hV he (unitary.mem_iff.mp (drive_unitary hB a)).1
    (unitary.mem_iff.mp (drive_unitary ha a)).1

/-- The formal relations are both necessary and sufficient even after
requiring a uniform approximation to a prescribed finite unitary dynamics. -/
theorem finite_control (d : ℕ) (T : Bracket ι → Mat E)
    (hB : ∀ i, (B i).IsHermitian) (he : 0 < e) (he' : e < 1) :
    Compatible (through ι d) T ↔
      ∃ R : ι → Mat (E ⊕ Hidden ι E d), Realizes d T B e R := by
  constructor
  · intro h
    obtain ⟨r,S,_,_,hr⟩ := (h.with_dynamics hB he he').exists
    exact ⟨_,hr⟩
  rintro ⟨_,h⟩
  exact h.relations

#print axioms drive
#print axioms drive_unitary
#print axioms drive_blend
#print axioms Realizes
#print axioms Realizes.relations
#print axioms Compatible.with_dynamics
#print axioms finite_control
end ADM.Quantum.LieCompress
