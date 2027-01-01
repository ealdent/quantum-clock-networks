import ClockFlow.PairBasis

/-! An exact characterization on the original Hilbert space of the
unordered two-cost model. -/
noncomputable section
namespace ClockFlow.TwoSite
open Matrix Rungs Cells
variable {n : ℕ} {E : Links n}

def PairProduct (E : Links n) (A : Op (2^n)) := ∃ U, Joint E U ∧ embed U=A

theorem realizes_all (c : Connected E) (many : 2≤n) (A : Op (2^n)) :
    PairProduct E A ↔ Reversible A ∧ A * flat _ = flat _ := by
  constructor
  · rintro ⟨U,h,rfl⟩
    refine ⟨embed_reversible h.unit,?_⟩
    rw [← embed_forbidden,← embed_mul,h.conserves.1]
  rintro ⟨⟨l,r⟩,q⟩
  let U : Table n := Matrix.of fun t s => ((2:ℂ)^n)⁻¹ * entry A t s
  have a : embed U=A := inverse_action A
  have u : Reversible U := by
    constructor <;> apply embed_injective <;>
      rw [embed_mul,embed_star,a,embed_one] <;> assumption
  have p : U*forbidden n = forbidden n := by
    apply embed_injective
    rw [embed_mul,embed_forbidden,a,q]
  have w : Fixed U (emptyWord n) := by
    intro i
    have g := congrArg (fun X : Table n => X i (emptyWord n)) p
    simp only [forbidden,mul_diagonal,diagonal_apply,if_true,mul_one] at g
    by_cases e : i=emptyWord n <;> simpa [e] using g
  exact ⟨U,(universal c many U).mpr ⟨u,w⟩,a⟩

theorem lift_target (k : Fin n) (M : Qubit) :
    embed (block k (fun _ => M)) = onSite k M := by
  let A : Table n := Matrix.of fun t s => ((2:ℂ)^n)⁻¹ * entry (onSite k M) t s
  have g : block k (fun _ => M) = A := by
    apply Matrix.ext
    intro t s
    have e : set t k (s k)=s ↔ t=set s k (t k) := by
      constructor
      · intro h; rw [← h]; simp
      intro h; rw [h]; simp
    simp only [block_val,A,of_apply,site_entry,← show set s k (t k)=Function.update s k (t k)
      from rfl,e]
    split_ifs
    · field_simp
    rw [mul_zero]
  rw [g]
  exact inverse_action _

theorem embed_add (U V : Table n) : embed (U+V) = embed U + embed V := by
  apply Matrix.ext
  intro i j
  simp only [embed,of_apply,add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem embed_sub (U V : Table n) : embed (U-V) = embed U - embed V := by
  apply Matrix.ext
  intro i j
  simp only [embed,of_apply,sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]

def flag : Qubit := diagonal (fun i => if i then 1 else 0)

theorem read_flag (i : Fin n) (v : Word n → ℂ) (s : Word n) :
    (block i (fun _ => flag) *ᵥ v) s = if s i then v s else 0 := by
  rw [row]
  simp only [flag,diagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    if_true,unchanged,one_mul]

theorem physical_control (i j : Fin n) (M : Qubit) :
    embed (gate j (readAt i) M) = 1 - onSite i flag + onSite i flag * onSite j M := by
  have z : gate j (readAt i) M =
      1 - block i (fun _ => flag) + block i (fun _ => flag) * block j (fun _ => M) := by
    apply operator_ext
    intro v s
    rw [gate_row,add_mulVec,sub_mulVec,one_mulVec,← mulVec_mulVec,Pi.add_apply,Pi.sub_apply,
      read_flag,read_flag,row]
    unfold readAt
    cases s i <;> simp
  rw [z,embed_add,embed_sub,embed_mul,embed_one,lift_target,lift_target]

end ClockFlow.TwoSite
