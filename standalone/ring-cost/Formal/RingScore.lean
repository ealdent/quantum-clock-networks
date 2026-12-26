import Formal.RingForest

/-!
The first Fourier moment and the weighted sum of squared differences.
The normalization is with respect to the maximally mixed input, so the
leaf score is a density and may exceed one before averaging.
-/
noncomputable section
namespace RingScore
open RingRows RingForest
open scoped ComplexConjugate

def optimum (n : ℕ) : ℝ := 1/2 + 2*(Real.sqrt 2 - 1)/2^n
def scale (n : ℕ) (r : ℝ) := (n:ℝ) * 2^n * r

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem target_mem (i : E) (s : Finset E) : s ∈ targets i ↔ i ∈ s := by simp [targets]

theorem target_count (i : E) : (targets i).card = 2^(Fintype.card E - 1) := by
  have eq : (targets i).card = ((Finset.univ.erase i).powerset).card := by
    refine Finset.card_bij' (fun s _ => s.erase i) (fun s _ => insert i s) ?_ ?_ ?_ ?_
    · intro s _
      exact Finset.mem_powerset.mpr (fun j hj =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,Finset.mem_univ _⟩)
    · intro s _
      simp [targets]
    · intro s h
      exact Finset.insert_erase ((target_mem _ _).mp h)
    · intro s h
      exact Finset.erase_insert (fun hi =>
        (Finset.notMem_erase i _) (Finset.mem_powerset.mp h hi))
  rw [eq,Finset.card_powerset,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]

theorem weights (many : 2 ≤ Fintype.card E) (i : E) {s : Finset E} (h : s ∈ targets i) :
    rate i s = 1 + (if s = {i} then Real.sqrt 2 - 1 else 0) +
      (if s = Finset.univ then Real.sqrt 2 - 1 else 0) := by
  have n : s ≠ ∅ := Finset.ne_empty_of_mem ((target_mem _ _).mp h)
  have e : s.erase i ≠ Finset.univ := by
    intro bad
    exact Finset.notMem_erase i s (by rw [bad]; exact Finset.mem_univ _)
  have diff : ({i} : Finset E) ≠ Finset.univ := by
    intro eq
    have p := congrArg Finset.card eq
    rw [Finset.card_univ,Finset.card_singleton] at p
    omega
  simp only [rate,RingForest.factor,e,n,Finset.erase_eq_empty_iff,false_or,or_false]
  by_cases a : s = {i}
  · simp only [if_pos a, if_neg (a ▸ diff : s ≠ Finset.univ)]
    ring
  · rw [if_neg a]
    split <;> ring

theorem weight_sum (many : 2 ≤ Fintype.card E) (i : E) :
    ∑ s ∈ targets i, rate i s = (2:ℝ)^(Fintype.card E) * optimum (Fintype.card E) := by
  calc
    _ = ∑ s ∈ targets i, (1 + (if s = {i} then Real.sqrt 2 - 1 else 0) +
        (if s = Finset.univ then Real.sqrt 2 - 1 else 0)) :=
      Finset.sum_congr rfl fun _ h => weights many i h
    _ = _ := by
      have first : ({i} : Finset E) ∈ targets i := by simp [targets]
      have last : (Finset.univ : Finset E) ∈ targets i := by simp [targets]
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_ite_eq',
        Finset.sum_ite_eq',if_pos first,if_pos last,target_count,nsmul_eq_mul]
      have power : (2:ℝ)^(Fintype.card E - 1) * 2 = 2^(Fintype.card E) := by
        rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      rw [Nat.cast_pow,Nat.cast_ofNat,mul_one,optimum,mul_add,
        mul_div_cancel₀ _ (by positivity)]
      linarith only [power]

def moment (b : Finset E → ℂ) (U : Report E) (i : E) (s : Finset E) :=
  (response b s * conj (U.value i * response b (s.erase i))).re

theorem square (b : Finset E → ℂ) (U : Report E) (i : E) (s : Finset E) :
    (error b U i s)^2 = ‖response b s‖^2 + ‖response b (s.erase i)‖^2 - 2*moment b U i s := by
  rw [error,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_mul,U.unit,one_mul]
  rfl

def sumScore (b : Finset E → ℂ) (U : Report E) :=
  ∑ i, ∑ s ∈ targets i, rate i s * moment b U i s

def leafScore (b : Finset E → ℂ) (U : Report E) (r : ℝ) :=
  sumScore b U / scale (Fintype.card E) r

theorem scale_pos {n : ℕ} {r : ℝ} (hn : 0 < n) (hr : 0 < r) : 0 < scale n r := by
  unfold scale
  positivity

end RingScore
