import Frontiers.time_gauge.extensions.Fringe

/-! A linear, norm-preserving involution followed by an energy-basis readout.
It preserves the energy of two copies of the equally spaced three-level clock. -/
namespace SizeRead
open Complex Finset
noncomputable section

abbrev Pair := Fin 3 × Fin 3
abbrev Joint := Pair → ℂ
def hi : Pair := (0,2)
def mid : Pair := (1,1)
theorem apart : hi ≠ mid := by decide
def joint (a : Triple) : Joint := fun i => a i.1 * a i.2
def weight (w : Joint) := ∑ i, ‖w i‖ ^ 2

def read (w : Joint) : Joint := fun i =>
  if i = hi then (w hi + w mid) / (Real.sqrt 2 : ℂ)
  else if i = mid then (w hi - w mid) / (Real.sqrt 2 : ℂ)
  else w i

theorem plus (w : Joint) : read w hi = (w hi + w mid) / (Real.sqrt 2 : ℂ) := by
  simp [read]

theorem minus (w : Joint) : read w mid = (w hi - w mid) / (Real.sqrt 2 : ℂ) := by
  simp [read,apart.symm]

theorem linear (v w : Joint) (z : ℂ) :
    read (z • v + w) = z • read v + read w := by
  funext i
  simp only [read,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> ring

theorem undo (w : Joint) : read (read w) = w := by
  have a : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have n : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  funext i
  by_cases x : i = hi
  · rw [x,plus,plus,minus]
    field_simp
    linear_combination -(w hi) * a
  by_cases y : i = mid
  · rw [y,minus,minus,plus]
    field_simp
    linear_combination -(w mid) * a
  simp [read,x,y]

theorem splitter (x y : ℂ) :
    ‖(x+y)/(Real.sqrt 2 : ℂ)‖^2 = (normSq x + normSq y + 2*(x*star y).re)/2 ∧
    ‖(x-y)/(Real.sqrt 2 : ℂ)‖^2 = (normSq x + normSq y - 2*(x*star y).re)/2 := by
  simp only [Complex.sq_norm,normSq_div,normSq_ofReal,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),
    normSq_add,normSq_sub,star_def]
  exact ⟨trivial,trivial⟩

theorem preserves (w : Joint) : weight (read w) = weight w := by
  have cut (f : Joint) :
      weight f = (∑ i ∈ (univ.erase hi).erase mid, ‖f i‖^2) + ‖f mid‖^2 + ‖f hi‖^2 := by
    rw [weight,← sum_erase_add _ (fun i => ‖f i‖^2) (mem_univ hi),
      ← sum_erase_add _ (fun i => ‖f i‖^2) (mem_erase.mpr ⟨apart.symm,mem_univ mid⟩)]
  have rest : (∑ i ∈ (univ.erase hi).erase mid, ‖read w i‖^2) =
      ∑ i ∈ (univ.erase hi).erase mid, ‖w i‖^2 := by
    apply sum_congr rfl
    intro i h
    simp [read,(mem_erase.mp h).1,(mem_erase.mp (mem_erase.mp h).2).1]
  rw [cut,cut w,rest,plus,minus,(splitter _ _).1,(splitter _ _).2,
    Complex.sq_norm (w mid),Complex.sq_norm (w hi)]
  ring

def generator (e : ℝ) (w : Joint) : Joint :=
  fun i => ((e * (i.1.val + i.2.val : ℕ) : ℝ) : ℂ) * w i

theorem conserves (e : ℝ) (w : Joint) : read (generator e w) = generator e (read w) := by
  funext i
  by_cases x : i = hi
  · subst i
    rw [plus]
    simp only [generator,plus]
    norm_num [hi,mid]
    ring
  by_cases y : i = mid
  · subst i
    rw [minus]
    simp only [generator,minus]
    norm_num [hi,mid]
    ring
  simp [generator,read,x,y]

theorem joint_mass (a : Triple) : weight (joint a) = (mass a)^2 := by
  simp only [weight,joint,Fintype.sum_prod_type,norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  simp [mass,Fin.sum_univ_succ,sq,add_assoc]

def probability (a : Triple) (i : Pair) := ‖read (joint a) i‖^2 / (mass a)^2

theorem normalized {a : Triple} (h : a ≠ 0) :
    (∀ i, 0 ≤ probability a i) ∧ ∑ i, probability a i = 1 := by
  refine ⟨fun i => div_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
  simp only [probability,← sum_div]
  rw [← weight,preserves,joint_mass,div_self (pow_ne_zero 2 (mass_pos h).ne')]

theorem contrast (a : Triple) :
    probability a hi - probability a mid = (fringe a).re := by
  rw [probability,probability,plus,minus,(splitter _ _).1,(splitter _ _).2,
    ← sub_div,fringe,← ofReal_pow,div_ofReal_re]
  congr 1
  have b : joint a mid = a 1^2 := by simp [joint,mid,sq]
  have d : joint a hi = a 0 * a 2 := rfl
  rw [b,d,cross,mul_assoc,Complex.mul_re]
  norm_num
  ring

end
end SizeRead
