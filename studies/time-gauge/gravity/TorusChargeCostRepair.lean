import TorusChargeCostTilt

/-! # A single compensating particle at each integer denominator -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}


def vector (i : AllMode) (j : I) : ℤ :=
  Sum.elim (fun _ => 0) (fun a => if a.2 then a.1.1.val j else -a.1.1.val j) i

theorem vector_cast (i : AllMode) (j : I) : (vector i j : ℝ) = component j i := by
  rcases i with g|⟨a,d⟩
  · simp [vector,component]
  cases d <;> simp [vector,component]

theorem vector_surjective (p : I → ℤ) : ∃ i, vector i = p := by
  by_cases hz : p = 0
  · exact ⟨.inl 0, hz.symm⟩
  by_cases hp : TensorForm.Forward p
  · exact ⟨.inr ((⟨p,hp⟩,0),true), rfl⟩
  have hn : TensorForm.Forward (-p) := not_not.mp (fun h => hp ((TensorForm.forward_iff hz).mpr h))
  refine ⟨.inr ((⟨-p,hn⟩,0),false),?_⟩
  funext j
  simp [vector]

def down (x : Labels) (R : Finset AllMode) (q : ℕ) (i : AllMode) : ℕ :=
  if i ∈ R then ⌊(q:ℝ) * ‖x i‖^2⌋₊ else 0

def mass (x : Labels) (R : Finset AllMode) (q : ℕ) (i : AllMode) : ℝ :=
  (down x R q i : ℝ) / q

theorem mass_nonneg (x : Labels) (R : Finset AllMode) (q : ℕ) (i : AllMode) :
    0 ≤ mass x R q i := by unfold mass; positivity

theorem mass_bounds (x : Labels) (R : Finset AllMode) {q : ℕ} (hq : 0 < q)
    {i : AllMode} (hi : i ∈ R) :
    ‖x i‖^2 - 1/(q:ℝ) ≤ mass x R q i ∧ mass x R q i ≤ ‖x i‖^2 := by
  have hp : 0 < (q:ℝ) := by positivity
  rw [mass,down,if_pos hi]
  constructor
  · rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hp,mul_comm]
    exact (Nat.lt_floor_add_one _).le
  rw [div_le_iff₀ hp,mul_comm]
  exact Nat.floor_le (by positivity)

/-- One lattice mode absorbs the complete integer charge, with the correct sign.
For a zero defect use one of the homogeneous slots. -/
theorem cancel (x : Labels) (R : Finset AllMode) (q : ℕ) :
    ∃ m, ∀ j : I,
    (∑ i ∈ R, mass x R q i * component j i) + 1/(q:ℝ) * component j m = 0 := by
  obtain ⟨m,hm⟩ := vector_surjective (fun j =>
    -∑ i ∈ R, (down x R q i:ℤ) * vector i j)
  refine ⟨m,fun j => ?_⟩
  have he := congrArg (fun v : I → ℤ => (v j : ℝ)) hm
  simp only [Int.cast_neg,Int.cast_sum,Int.cast_mul,Int.cast_natCast,vector_cast] at he
  rw [he]
  simp only [mass,div_mul_eq_mul_div,← Finset.sum_div,one_mul,neg_div,add_neg_cancel]

/-- Intensities add on overlap. All nonzero input phases are retained. -/
def repaired (x : Labels) (R : Finset AllMode) (q : ℕ) (m : AllMode) : Labels :=
  fun i => Real.sqrt (mass x R q i + if i = m then 1/(q:ℝ) else 0) • phase (x i)

theorem repaired_sq (x : Labels) (R : Finset AllMode) (q : ℕ) (m i : AllMode) :
    ‖repaired x R q m i‖^2 = mass x R q i + if i = m then 1/(q:ℝ) else 0 := by
  rw [repaired,norm_smul,phase_unit,mul_one,Real.norm_eq_abs,sq_abs,Real.sq_sqrt]
  exact add_nonneg (mass_nonneg _ _ _ _) (by split <;> positivity)

theorem repaired_support (x : Labels) (R : Finset AllMode) (q : ℕ) (m i : AllMode)
    (hi : i ∉ insert m R) : repaired x R q m i = 0 := by
  rw [Finset.mem_insert, not_or] at hi
  simp [repaired,hi.1,hi.2,mass,down]

theorem repaired_ne (x : Labels) (R : Finset AllMode) {q : ℕ} (hq : 0 < q) (m : AllMode) :
    repaired x R q m ≠ 0 := by
  intro h
  have ht : 0 < ‖repaired x R q m m‖^2 := by
    rw [repaired_sq,if_pos rfl]
    exact add_pos_of_nonneg_of_pos (mass_nonneg _ _ _ _) (by positivity)
  simp [h] at ht

theorem repaired_close (x : Labels) (R : Finset AllMode) {q : ℕ} (hq : 0 < q)
    {δ : ℝ} (hd : 0 < δ) (hqd : 1/(q:ℝ) < δ^2) (m : AllMode) {i : AllMode} (hi : i ∈ R) :
    ‖repaired x R q m i - x i‖ < δ := by
  have h := mass_bounds x R hq hi
  apply phase_close hd (add_nonneg (mass_nonneg x R q i) (by split <;> positivity))
  · exact (sub_lt_sub_left hqd _).trans_le
      (h.1.trans (le_add_of_nonneg_right (by split <;> positivity)))
  exact add_lt_add_of_le_of_lt h.2 (by split <;> first | exact hqd | positivity)

theorem repaired_sum (x : Labels) (R : Finset AllMode) (q : ℕ) (m : AllMode)
    (w : AllMode → ℝ) :
    (∑ i ∈ insert m R, ‖repaired x R q m i‖^2 * w i) =
      (∑ i ∈ R, mass x R q i * w i) + 1/(q:ℝ) * w m := by
  simp only [repaired_sq,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_insert_self,if_true]
  congr 1
  symm
  exact Finset.sum_subset (Finset.subset_insert m R) (fun i _ hi => by simp [mass,down,hi])

#print axioms cancel
#print axioms repaired_sum

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
