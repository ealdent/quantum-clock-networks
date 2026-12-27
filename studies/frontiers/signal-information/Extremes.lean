import Frontiers.signal_information.extensions.Ensemble
import Frontiers.signal_information.FannesCounterexample

/-! Explicit dimensions and quantifiers for the archived examples. -/
namespace SignalLab
open SignalInfo Matrix Finset
open scoped ComplexOrder
noncomputable section

def third (_ : Fin 3) : ℝ := 1/3

theorem thirds (i : Fin 3) : 0 < third i := by norm_num [third]

theorem gram_third {d : ℕ} (y : Vectors 3 d) (i j : Fin 3) :
    gram third y i j = (1/3:ℂ) * overlap y i j := by
  rw [entries thirds]
  simp only [third,Real.sqrt_mul_self (by norm_num : (0:ℝ) ≤ 1/3)]
  norm_num

theorem three (c : ℝ) (h : (equi3 (1/3) (c/3)).PosSemidef) :
    ∃ x : Vectors 3 3, Units x ∧ (∀ i j, i ≠ j → overlap x i j = (c:ℂ)) ∧
      info thirds x = vNEntropy (toComplex_posSemidef h).isHermitian := by
  obtain ⟨x,u,e,s⟩ := realize thirds h (by intro i; fin_cases i <;> simp [third,equi3])
  refine ⟨x,u,?_,s⟩
  intro i j ne
  have f : equi3 (1/3) (c/3) i j = c/3 := by
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | rfl
  have a := gram_third x i j
  rw [e,toComplex,Matrix.map_apply,f,Complex.ofReal_div,Complex.ofReal_ofNat] at a
  linear_combination -3*a

/-- Positive triple product, and no increase of entropy when every
overlap magnitude is at least its original value. -/
theorem no_D1 :
    ∃ x : Vectors 3 3, Units x ∧
      (∀ i j, i ≠ j → overlap x i j = 1/4) ∧
      ∀ (d : ℕ) (y : Vectors 3 d), Units y →
      (∀ i j, i ≠ j → (1/4:ℝ) ≤ ‖overlap y i j‖) → info thirds y ≤ info thirds x := by
  have e : equi3 (1/3) (1/4/3) = jozsaD1Gram := by norm_num [jozsaD1Gram]
  obtain ⟨x,u,h,s⟩ := three (1/4) (e.symm ▸ jozsaD1Gram_posSemidef)
  refine ⟨x,u,by simpa using h,?_⟩
  intro d y v w
  rw [s,gram_info thirds]
  refine le_trans (jozsa_schlienz_D1_impossible (gram_pos third y)
    (fun i => by rw [diag thirds y v,third]; norm_num) ?_)
    (congr_entropy (congrArg toComplex e.symm) _ _).le
  intro i j ne
  rw [gram_third,norm_mul]
  norm_num
  linarith [w i j ne]

/-- Negative triple product, and no decrease of entropy under a
simultaneous decrease of all overlap magnitudes. -/
theorem no_D2 :
    ∃ x : Vectors 3 3, Units x ∧
      (∀ i j, i ≠ j → overlap x i j = -1/4) ∧
      ∀ (d : ℕ) (y : Vectors 3 d), Units y →
      (∀ i j, i ≠ j → ‖overlap y i j‖ ≤ 1/4) → info thirds x ≤ info thirds y := by
  have e : equi3 (1/3) (-1/4/3) = jozsaD2Gram := by norm_num [jozsaD2Gram]
  obtain ⟨x,u,h,s⟩ := three (-1/4) (e.symm ▸ jozsaD2Gram_posSemidef)
  refine ⟨x,u,by simpa using h,?_⟩
  intro d y v w
  rw [s,gram_info thirds]
  refine le_trans (congr_entropy (congrArg toComplex e) _ _).le
    (jozsa_schlienz_D2_impossible (gram_pos third y)
    (fun i => by rw [diag thirds y v,third]; norm_num) ?_)
  intro i j ne
  rw [gram_third,norm_mul]
  norm_num
  linarith [w i j ne]

/-- A counterexample to the *four*-label extension. The conjecture
in the original paper has three labels. Both weighted Gram matrices
below are positive definite. Their realizing pure states have rank one. -/
theorem four_signals {t : ℝ} (ht : 0 < t) (lt : t < 1/2) :
    ∃ x y : Vectors 4 4, Units x ∧ Units y ∧
      (∀ i j, overlap y i j = (‖overlap x i j‖:ℂ)) ∧
      let p : Fin 4 → ℝ := fun _ => 1/4
      let hp : ∀ i, 0 < p i := fun _ => by dsimp [p]; norm_num
      gram p x = toComplex (fannesH t) ∧ gram p y = toComplex (fannesAbsH t) ∧
      info hp y < info hp x := by
  let p : Fin 4 → ℝ := fun _ => 1/4
  have hp : ∀ i, 0 < p i := fun _ => by norm_num [p]
  obtain ⟨x,u,h,s⟩ := realize hp (fannesH_posDef ht lt).posSemidef
    (by intro i; fin_cases i <;> simp [p,fannesH,signedC4])
  obtain ⟨y,v,k,w⟩ := realize hp (fannesAbsH_posDef ht lt).posSemidef
    (by intro i; fin_cases i <;> simp [p,fannesAbsH,unsignedC4])
  refine ⟨x,y,u,v,?_,h,k,?_⟩
  · intro i j
    have xg := gram_norm hp x i j
    rw [h,toComplex,Matrix.map_apply,Complex.norm_real,Real.norm_eq_abs,
      fannes_abs_eq ht.le] at xg
    have yg := entries hp y i j
    rw [k,toComplex,Matrix.map_apply,xg,Complex.ofReal_mul] at yg
    exact (mul_left_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr
      (mul_pos (hp i) (hp j))).ne') yg).symm
  · change info hp y < info hp x
    rw [s,w]
    exact (fannes_conjecture1_counterexample ht lt).1

end
end SignalLab
