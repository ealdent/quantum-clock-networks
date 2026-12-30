import JetStatesMomentBound

/-! # Finite variance samples indistinguishable by bounded-degree tests -/
noncomputable section
namespace ADM.Quantum.JetStates.Cloud
open HalfFock.Moments MeasureTheory Polynomial
open scoped NNReal
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1180000

def sum : List ℝ≥0 → ℂ[X] → ℂ
  | [],_ => 0
  | a::xs,p => p.eval ((a:ℝ):ℂ) + sum xs p

theorem append (xs ys : List ℝ≥0) (p : ℂ[X]) :
    sum (xs++ys) p = sum xs p + sum ys p := by
  induction xs with
  | nil => rw [List.nil_append,sum,zero_add]
  | cons a xs ih => rw [List.cons_append,sum,ih,sum,add_assoc]

theorem sub (xs : List ℝ≥0) (p q : ℂ[X]) :
    sum xs (p-q) = sum xs p - sum xs q := by
  induction xs with
  | nil => rw [sum,sum,sum,sub_zero]
  | cons a xs ih => rw [sum,eval_sub,ih,sum,sum]; abel

def up (p : ℂ[X]) := p.comp (X + C 1)

theorem shift (xs : List ℝ≥0) (p : ℂ[X]) :
    sum (xs.map (· + 1)) p = sum xs (up p) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,sum,ih,sum,up,eval_comp,eval_add,eval_X,eval_C,NNReal.coe_add,
      NNReal.coe_one,Complex.ofReal_add,Complex.ofReal_one]

theorem difference {n : ℕ} (p : ℂ[X]) (h : p.natDegree ≤ n+1) :
    (p-up p).natDegree ≤ n := by
  have hd : (up p).natDegree = p.natDegree := by
    rw [up,natDegree_comp,natDegree_X_add_C,mul_one]
  have hl : (up p).leadingCoeff = p.leadingCoeff := by
    rw [up,leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
      leadingCoeff_X_add_C,one_pow,mul_one]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_sub]
  by_cases he : p.natDegree = k
  · rw [← he,coeff_natDegree,← hd,coeff_natDegree,hl,sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k),
      coeff_eq_zero_of_natDegree_lt (by omega : (up p).natDegree < k),sub_zero]

/-- Interlace one shifted copy of the other sample at each step. -/
theorem samples (n : ℕ) : ∃ xs ys : List ℝ≥0, 0 ∈ xs ∧ 0 ∉ ys ∧
    xs.length = ys.length ∧ ∀ p : ℂ[X], p.natDegree ≤ n → sum xs p = sum ys p := by
  induction n with
  | zero =>
    refine ⟨[0],[1],by simp,by simp,rfl,?_⟩
    intro p hp
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)]
    simp only [sum,eval_C]
  | succ n ih =>
    obtain ⟨xs,ys,hx,hy,he,h⟩ := ih
    refine ⟨xs ++ ys.map (· + 1),ys ++ xs.map (· + 1),
      List.mem_append_left _ hx,?_,?_,?_⟩
    · intro hz
      rcases List.mem_append.mp hz with hm|hm
      · exact hy hm
      obtain ⟨t,_,ht⟩ := List.mem_map.mp hm
      exact (show 0 < t + 1 by positivity).ne' ht
    · rw [List.length_append,List.length_append,List.length_map,List.length_map,he]
    · intro p hp
      have hh := h _ (difference p hp)
      rw [sub,sub] at hh
      rw [append,append,shift,shift]
      exact sub_eq_sub_iff_add_eq_add.mp hh

def nodes : List ℝ≥0 → ℂ[X]
  | [] => 1
  | a::xs => (X - C ((a:ℝ):ℂ)) * nodes xs

theorem nodes_ne {xs : List ℝ≥0} (h : 0 ∉ xs) : (nodes xs).eval 0 ≠ 0 := by
  induction xs with
  | nil => rw [nodes,eval_one]; exact one_ne_zero
  | cons a xs ih =>
    have ha : a ≠ 0 := fun e => h (e ▸ List.mem_cons_self)
    rw [nodes,eval_mul,eval_sub,eval_X,eval_C,zero_sub]
    exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr ha)))
      (ih (fun h' => h (List.mem_cons_of_mem _ h')))

theorem nodes_zero {a : ℝ≥0} {xs : List ℝ≥0} (h : a ∈ xs) :
    (nodes xs).eval ((a:ℝ):ℂ) = 0 := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    rw [nodes,eval_mul,eval_sub,eval_X,eval_C]
    rcases List.mem_cons.mp h with rfl|ht
    · rw [sub_self,zero_mul]
    · rw [ih ht,mul_zero]

theorem sum_vanish (xs : List ℝ≥0) (p : ℂ[X])
    (h : ∀ a ∈ xs, p.eval ((a:ℝ):ℂ) = 0) : sum xs (square p) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [sum,ih (fun _ h' => h _ (List.mem_cons_of_mem _ h')),add_zero,square,
      eval_mul,h a List.mem_cons_self,mul_zero]

#print axioms difference
#print axioms samples
#print axioms nodes_ne
#print axioms sum_vanish
end ADM.Quantum.JetStates.Cloud
