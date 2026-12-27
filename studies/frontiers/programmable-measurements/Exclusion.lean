import Frontiers.programmable_measurements.extensions.Budget

/-! A three-outcome qubit test which separates the convex hull from
arbitrary POVMs. Each input rules out the outcome with its own name.
This file proves the lower bound against all sharp mixtures. -/
namespace ProgMenu.Trine
open Matrix ProgMeas
open scoped ComplexOrder
noncomputable section

abbrev Q := Fin 2 → ℂ
abbrev Op := Mat (Fin 2)
def r := Real.sqrt 3
theorem r_sq : r^2 = 3 := Real.sq_sqrt (by norm_num)
theorem r_pos : 0 < r := Real.sqrt_pos.2 (by norm_num)
theorem r_lt : r < 2 := by nlinarith [r_sq]
theorem rC : (r:ℂ)^2 = 3 := by exact_mod_cast r_sq

theorem conj2 : starRingEnd ℂ 2 = 2 := map_ofNat _ _
def v : Fin 3 → Q := ![![1,0],![-1/2,r/2],![-1/2,-(r:ℂ)/2]]

theorem unit (j : Fin 3) : star (v j) ⬝ᵥ v j = 1 := by
  fin_cases j <;> norm_num [conj2,v, dotProduct, Fin.sum_univ_two] <;> linear_combination rC / 4

theorem dot {i j : Fin 3} (h : i ≠ j) : star (v i) ⬝ᵥ v j = -1/2 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
    (norm_num [conj2,v,dotProduct,Fin.sum_univ_two] <;> linear_combination -rC / 4)

def proj (j : Fin 3) := ketBra (v j)

theorem proj_state (j : Fin 3) : IsState (proj j) :=
  ketBra_isState (by simpa only [dotProduct,Pi.star_apply] using unit j)

theorem tight : ∑ j, proj j = (3/2:ℝ) • (1:Op) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [conj2,proj,v,Fin.sum_univ_succ,ketBra,Matrix.one_apply,Complex.real_smul] <;>
    first | (ring_nf; done) | linear_combination rC / 2

def read (A : Op) (x : Q) : ℝ := (star x ⬝ᵥ A *ᵥ x).re

theorem binary_ineq {A B : Op} (ha : A.PosSemidef) (hb : B.PosSemidef) (one : A+B = 1)
    {i j : Fin 3} (ne : i ≠ j) :
    1-r/2 ≤ read A (v i) + read B (v j) := by
  let u := v i
  let w := v j
  let t := 2 + r
  have sum (x y : Q) : star x ⬝ᵥ A *ᵥ y + star x ⬝ᵥ B *ᵥ y = star x ⬝ᵥ y := by
    rw [← dotProduct_add,← add_mulVec,one,one_mulVec]
  have s₁ : star u ⬝ᵥ A *ᵥ u + star u ⬝ᵥ B *ᵥ u = 1 := (sum u u).trans (unit i)
  have s₂ : star w ⬝ᵥ A *ᵥ w + star w ⬝ᵥ B *ᵥ w = 1 := (sum w w).trans (unit j)
  have s₃ : star u ⬝ᵥ A *ᵥ w + star u ⬝ᵥ B *ᵥ w = -1/2 := (sum u w).trans (dot ne)
  have s₄ : star w ⬝ᵥ A *ᵥ u + star w ⬝ᵥ B *ᵥ u = -1/2 := (sum w u).trans (dot ne.symm)
  have a : 0 ≤ read A (t • u + w) := ha.re_dotProduct_nonneg _
  have b : 0 ≤ read B (u + t • w) := hb.re_dotProduct_nonneg _
  have z : read A (t • u + w) + read B (u + t • w) =
      (t^2-1) * (read A u + read B w) - t + 2 := by
    have e :
        star (t • u + w) ⬝ᵥ A *ᵥ (t • u + w) + star (u + t • w) ⬝ᵥ B *ᵥ (u + t • w) =
        ((t^2-1:ℝ):ℂ) * (star u ⬝ᵥ A *ᵥ u + star w ⬝ᵥ B *ᵥ w) - t + 2 := by
      simp only [mulVec_add,mulVec_smul,star_add,star_smul,star_trivial,add_dotProduct,
        dotProduct_add,smul_dotProduct,dotProduct_smul,Complex.real_smul,Complex.ofReal_sub,
        Complex.ofReal_one,Complex.ofReal_pow]
      linear_combination s₁ + s₂ + (t:ℂ) * s₃ + (t:ℂ) * s₄
    simpa only [read,Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re,Complex.re_ofNat] using congrArg Complex.re e
  have k : (t^2-1)*(1-r/2) - t + 2 = 0 := by
    unfold t
    linear_combination (-1-r/2)*r_sq
  have ht : 0 < t^2-1 := by unfold t; nlinarith [r_pos]
  exact le_of_mul_le_mul_left (by change _ ≤ _ * (read A u + read B w); linarith) ht

def loss (P : Target 2 3) := ∑ j, read (P j) (v j)

theorem missing {P : Target 2 3} (h : P ∈ allSharp 2 3) :
    P 0 = 0 ∨ P 1 = 0 ∨ P 2 = 0 := by
  obtain ⟨s,a,b⟩ := h
  rw [Fin.sum_univ_succ, Fin.sum_univ_two] at a
  have z (j : Fin 3) (e : s j = 0) : P j = 0 :=
    (isProjMeas_posSemidef b j).trace_eq_zero_iff.mp (by rw [b.2.2.2.2 j,e,Nat.cast_zero])
  simp only [Fin.succ_zero_eq_one,Fin.succ_one_eq_two] at a
  rcases (show s 0 = 0 ∨ s 1 = 0 ∨ s 2 = 0 by omega) with e | e | e
  · exact Or.inl (z _ e)
  · exact Or.inr (Or.inl (z _ e))
  · exact Or.inr (Or.inr (z _ e))

theorem sharp_floor {P : Target 2 3} (h : P ∈ allSharp 2 3) : 1-r/2 ≤ loss P := by
  have empty := missing h
  obtain ⟨_,_,q⟩ := h
  obtain ⟨p,a⟩ := isProjMeas_isPOVM q
  rw [loss,Fin.sum_univ_succ,Fin.sum_univ_two]
  rw [Fin.sum_univ_succ,Fin.sum_univ_two] at a
  have z (j : Fin 3) : read 0 (v j) = 0 := by simp [read]
  rcases empty with e | e | e
  · simp [e,z] at a ⊢
    apply sub_le_iff_le_add.mp
    exact binary_ineq (i := 1) (j := 2) (p 1) (p 2) a (by decide)
  · simp [e,z] at a ⊢
    apply sub_le_iff_le_add.mp
    exact binary_ineq (i := 0) (j := 2) (p 0) (p 2) a (by decide)
  · simp [e,z] at a ⊢
    apply sub_le_iff_le_add.mp
    exact binary_ineq (i := 0) (j := 1) (p 0) (p 1) a (by decide)

theorem floor {P : Target 2 3} (h : P ∈ simulable 2 3) : 1-r/2 ≤ loss P := by
  have cv : Convex ℝ {P : Target 2 3 | 1-r/2 ≤ loss P} := by
    intro P hp Q hq a b ha hb hab
    change 1-r/2 ≤ loss P at hp
    change 1-r/2 ≤ loss Q at hq
    change 1-r/2 ≤ loss (a • P + b • Q)
    simp only [loss,read,Pi.add_apply,Pi.smul_apply,Matrix.add_mulVec,Matrix.smul_mulVec,
      dotProduct_add,dotProduct_smul,Complex.add_re,Complex.smul_re,smul_eq_mul,
      Finset.sum_add_distrib,← Finset.mul_sum]
    have w := add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    rw [← add_mul,hab,one_mul] at w
    exact w
  exact convexHull_min (fun {_} p => sharp_floor p) cv h

end
end ProgMenu.Trine
