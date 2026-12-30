import ModularTime.ThreePhases

/-! A shared ensemble on the two trajectories. Every outcome has
positive probability. Their matrix average is diagonal in both
accounts, with the same populations. -/
namespace ModularTime.Returns
open Set Real Finset
open scoped ComplexConjugate
noncomputable section
variable {a s t : ℝ}

abbrev Label := Fin 3 × Fin 3
def law (x : Label) := weights x.1 * weights x.2
def earlier (x : Label) := tick (√2) (index x.1,index x.2)
def later (x : Label) := tick (√2) (index x.1,index x.2-index x.1)
def signal (x : Label) := vec (wave x.1,wave x.2)
def scale : Fin 3 → ℂ := ![1/2,1/2, (↑(√2) : ℂ)/2]
def mass : Fin 3 → ℂ := ![1/4,1/4,1/2]

theorem laws : (∀ x, 0 < law x) ∧ ∑ x, law x = 1 := by
  constructor
  · exact fun _ => mul_pos (weights_pos _) (weights_pos _)
  rw [Fintype.sum_prod_type]
  simp [law,← mul_sum,weights_total]

theorem common (x : Label) :
    state (√2) (earlier x) = signal x ∧ state (√2+1) (later x) = signal x := by
  have p : state (√2) (earlier x) = signal x := by
    rw [state,earlier,coordinate]
    rfl
  exact ⟨p,(congrArg vec (matched (√2) (index x.1,index x.2))).symm.trans p⟩

theorem separate (i : Fin 3) (x : Label) :
    signal x i = scale i * layer (i == 1) x.1 * layer (i == 2) x.2 := by
  fin_cases i <;> simp [signal,vec,scale,layer] <;> ring

def cell (b c : Bool) (i : Fin 3) := (weights i:ℂ) * (layer b i * conj (layer c i))

theorem flat (b c : Bool) : (∑ i, cell b c i) = if b = c then 1 else 0 := layer_sum b c

theorem diagonal (i j : Fin 3) :
    (∑ x, (law x:ℂ) * (signal x i * conj (signal x j))) = if i = j then mass i else 0 := by
  have q : ((↑(√2):ℂ))^2 = 2 := by exact_mod_cast sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [Fintype.sum_prod_type]
  calc
    _ = scale i * conj (scale j) * (∑ k, cell (i == 1) (j == 1) k) *
        (∑ l, cell (i == 2) (j == 2) l) := by
      rw [Finset.mul_sum, Finset.mul_sum, sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun l _ => ?_
      simp [law,separate,cell]
      ring
    _ = _ := by
      rw [flat,flat]
      by_cases e : i = j
      · rw [e,if_pos rfl,if_pos rfl,if_pos rfl,mul_one,mul_one]
        fin_cases j <;> norm_num [mass,scale,map_ofNat]
        linear_combination (1/4:ℂ) * q
      have k : ∀ i j : Fin 3, i ≠ j → (i == 1) ≠ (j == 1) ∨ (i == 2) ≠ (j == 2) := by decide
      rw [if_neg e]
      rcases k i j e with u|u
      · rw [if_neg u,mul_zero,zero_mul]
      rw [if_neg u,mul_zero]

theorem equal_ensemble :
    (∀ x, 0 < law x) ∧ ∑ x, law x = 1 ∧
    (∀ x, state (√2) (earlier x) = state (√2+1) (later x)) ∧
    (∀ i j, (∑ x, (law x:ℂ) * (state (√2) (earlier x) i * conj (state (√2) (earlier x) j))) =
      if i = j then mass i else 0) ∧
    ∑ j, conj (state (√2) π j) * state (√2+1) π j = 0 := by
  refine ⟨laws.1,laws.2,fun x => (common x).1.trans (common x).2.symm,?_,orthogonal _⟩
  intro i j
  simp_rw [fun x => (common x).1]
  exact diagonal i j

end
end ModularTime.Returns
