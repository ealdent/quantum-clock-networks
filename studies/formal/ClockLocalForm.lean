import Formal.ClockBranch

/-!
An explicit short-range quadratic form with no program registers.
The diagonal even on illegal words uses the locally inferred bit.
All pairs of words, including non-transitions, are covered.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable (h : Program.Field (ZMod n)) (u : Psi n q) (z w : Basis n q)

def up := ∑ i, if Rise z w i then
    Complex.normSq (h.amp i (coin w.2 i) * u z - u w) else 0

def step := up h u z w + up h u w z +
  (if Drift z w then Complex.normSq (u z - u w) else 0)

def rent := Wall.offset (table (coin z.2)) z

def localEnergy := (∑ a, rent a * Complex.normSq (u a)) +
  (∑ a, ∑ b, step h u a b) / 2

omit [NeZero q] in
theorem no_up (d : ¬ ∃ i, Rise z w i) : up h u z w = 0 :=
  sum_eq_zero fun i _ => if_neg (fun k => d ⟨i,k⟩)

omit [NeZero q] in
theorem collapse (i : ZMod n) (a : Rise z w i) : up h u z w = totalEdge h u z w := by
  rw [up,branch h u a,sum_eq_single i,if_pos a]
  · exact fun j _ ne => if_neg (fun m => ne (m.unique a))
  simp

omit [NeZero q] in
theorem edge_formula : totalEdge h u z w = step h u z w := by
  rw [step]
  by_cases d : Drift z w
  · rw [travel h u d,no_up h u z w (by rintro ⟨_,r⟩; exact r.change d.1),
      no_up h u w z (by rintro ⟨_,r⟩; exact r.change d.1.symm),if_pos d,zero_add,zero_add]
  rw [if_neg d,add_zero]
  by_cases a : ∃ i, Rise z w i
  · obtain ⟨i,r⟩ := a
    rw [collapse h u z w i r,no_up h u w z (by rintro ⟨_,k⟩; exact r.asymm k),add_zero]
  rw [no_up h u z w a,zero_add]
  by_cases b : ∃ i, Rise w z i
  · obtain ⟨i,r⟩ := b
    rw [collapse h u w z i r,edge_symm]
  rw [no_up h u w z b]
  refine sum_eq_zero fun p _ => if_neg (mt bond_iff.mp ?_)
  rintro (⟨i,r,_⟩|⟨i,r,_⟩|k)
  · exact a ⟨i,r⟩
  · exact b ⟨i,r⟩
  exact d k

omit [NeZero q] in
theorem rent_eq {p : ZMod n → Bool} (m : Match z.2 p) :
    Wall.offset (table p) z = rent z := by
  unfold Wall.offset rent Wall.offset Wall.price Wall.faults
  congr 2
  refine sum_congr rfl fun i _ => ?_
  by_cases k : z.2 i = none
  · simp [Wall.passesAt,k]
  simp only [Wall.passesAt,table,run,m i k]

omit [NeZero q] in
theorem rent_sum :
    (∑ p, Wall.offset (table p) z * Complex.normSq (encode h q u p z)) =
      rent z * Complex.normSq (u z) := by
  rw [← row h u z,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases k : Match z.2 p
  · rw [rent_eq z k]
  have b : encode h q u p z = 0 := by
    change init _ _ * u z = 0
    rw [incompatible h k,zero_mul]
  rw [b,map_zero,mul_zero,mul_zero]

theorem collect {B : Type} [Fintype B] (F : Board (graph n) B)
    (f : Wall.Wave n q B) (R : Wall.Space n q B → ℝ)
    (T : Wall.Space n q B → Wall.Space n q B → ℝ)
    (a : ∀ z, ∑ p, Wall.offset (run F p) z * Complex.normSq (f p z) = R z)
    (b : ∀ z w, ∑ p, Laplacian.edge (Wall.Bond (run F p)) (f p) z w = T z w) :
    ∀ inst : Fintype (Wall.Space n q B), (∑ p, Wall.energy (run F p) (f p)) =
      (∑ z ∈ @univ _ inst, R z) +
        (∑ z ∈ @univ _ inst, ∑ w ∈ @univ _ inst, T z w) / 2 := by
  let std : Fintype (Wall.Space n q B) := inferInstance
  intro inst
  have eq := Subsingleton.elim inst std
  subst inst
  simp only [Wall.energy,Laplacian.energy,sum_add_distrib,← sum_div]
  congr 1
  · rw [sum_comm]; exact sum_congr rfl fun z _ => a z
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun w _ => b z w

theorem physical : cost h u = localEnergy h u := by
  rw [cost,Wall.joint,no_field,add_zero]
  exact collect (parity (graph n)) (encode h q u) (fun z => rent z * Complex.normSq (u z))
    (step h u) (rent_sum h u) (edge_formula h u) (inferInstance : Fintype (Basis n q))

end ClockNetwork.Fresh
