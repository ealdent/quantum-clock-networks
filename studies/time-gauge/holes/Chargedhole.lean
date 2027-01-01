import Gravitytime

/- **Time inside every black hole, in every state.**

Inside a black hole that does not turn, space is a tube. It has a length `X` and a radius `Y`, and nothing changes along the tube. The equation without time is one for a state of these two numbers and of the content. The hole can have a charge `Q`, and there can be a cosmological constant `Λ`.

**What is proved** (`inside_time`, `inside_age`). Take any state that obeys this equation where both sizes are positive, with any order of the factors and any content whose energy depends smoothly on the two sizes. Take the inside of any black hole: any mass `M`, with `X² = 2M/Y - 1 - Q²/Y² + Λ Y²/3`, as in the solutions of Schwarzschild, of Reissner and Nordström, and of Kottler. The radius `Y` falls from a start to any smaller value, as long as `X²` stays positive. There is a packet along this history. What the state says about the content along it follows Schrödinger's equation. A body at rest in the tube gets older by `∫ dY / √(2M/Y - 1 - Q²/Y² + Λ Y²/3)`. This is the time that relativity gives it on the way inwards.

The other way around, every history of the two sizes has a mass that does not change, and in the time of a body at rest the radius moves inwards or outwards with the speed `√(2M/Y - 1 - Q²/Y² + Λ Y²/3)` (`mass_kept`, `radius_moves`). So every history on which the radius moves is the inside of such a black hole, inwards or outwards. Nothing is said about the length on a history on which the radius stands still. Such histories exist for some numbers, and they are not the inside of a black hole.

So one state contains this for every mass at once. Nothing has to be asked of the state. The error is the one of `Anytime.any_time`: at most `D / √K` times the neighbours of the answer, and a part that falls with a power of `1 / √K` for the rest of the state.

**What this does not show.** If the state has no weight for a mass, the answer along this history is almost zero, and the theorem says nothing about it. The horizon (`X = 0`) and the centre (`Y = 0`) are left out. Gravity has only the two sizes here. The hole does not turn, and the charge is a fixed number. The content is so light that it does not change the history: the mass `M` belongs to the history and not to the content. -/
namespace Chargedhole
open scoped InnerProductSpace
open Set Function Movingwave Historywave Anylaw Anyhistory Anyevolution Anypart Anylapse Anygoes Strongweak

/-! ### The equation inside -/

/-- The two sizes are positive. The first is the length of the tube and the second its radius. -/
def inner : Set (Fin 2 → ℝ) := {q | 0 < q 0 ∧ 0 < q 1}

theorem inner_open : IsOpen inner := (isOpen_lt continuous_const (continuous_apply 0)).inter (isOpen_lt continuous_const (continuous_apply 1))

/-- The metric on the two sizes that relativity gives: Hamilton's function has the term `-2 p_X p_Y / Y + X p_X² / Y²`. -/
noncomputable def tubes (q : Fin 2 → ℝ) (i j : Fin 2) : ℝ := if i = 0 then if j = 0 then q 0 / q 1 ^ 2 else -(q 1)⁻¹ else if j = 0 then -(q 1)⁻¹ else 0

/-- The potential: the curvature of the tube, the cosmological constant and the field of the charge. -/
noncomputable def well (Λ Q : ℝ) (q : Fin 2 → ℝ) : ℝ := q 0 * (-1 + Λ * q 1 ^ 2 + Q ^ 2 / q 1 ^ 2)

/-- The lapse for which the radius falls by one in one step: one over the length of the tube. -/
noncomputable def pace (q : Fin 2 → ℝ) : ℝ := (q 0)⁻¹

/-- The square of the length of the tube at the radius `Y`. It is minus the function of Schwarzschild, of Reissner and Nordström, and of Kottler. -/
noncomputable def long (M Q Λ Y : ℝ) : ℝ := 2 * M / Y - 1 - Q ^ 2 / Y ^ 2 + Λ * Y ^ 2 / 3

section smooth
variable {m : WithTop ℕ∞}
theorem first_smooth (i : Fin 2) : ContDiffOn ℝ m (fun q : Fin 2 → ℝ => q i) inner := (contDiff_apply ℝ ℝ i).contDiffOn
theorem turned_smooth : ContDiffOn ℝ m (fun q : Fin 2 → ℝ => (q 1)⁻¹) inner := (first_smooth 1).inv fun _ h => h.2.ne'
theorem pace_smooth : ContDiffOn ℝ m pace inner := (first_smooth 0).inv fun _ h => h.1.ne'

theorem tubes_smooth (i j : Fin 2) : ContDiffOn ℝ m (fun q => tubes q i j) inner := by
  unfold tubes
  split_ifs
  · exact (first_smooth 0).div ((first_smooth 1).pow 2) fun _ h => pow_ne_zero 2 h.2.ne'
  · exact turned_smooth.neg
  · exact turned_smooth.neg
  · exact contDiffOn_const

theorem well_smooth (Λ Q : ℝ) : ContDiffOn ℝ m (well Λ Q) inner :=
  (first_smooth 0).mul ((contDiffOn_const.add (contDiffOn_const.mul ((first_smooth 1).pow 2))).add (contDiffOn_const.div ((first_smooth 1).pow 2) fun _ h => pow_ne_zero 2 h.2.ne'))
end smooth

theorem tubes_even (q : Fin 2 → ℝ) (i j : Fin 2) : tubes q i j = tubes q j i := by
  fin_cases i <;> fin_cases j <;> simp [tubes]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The equation inside, with any order of the factors (`a`, `r`, `d`) and the energy `E` of the content. -/
noncomputable def law (Λ Q : ℝ) (a : (Fin 2 → ℝ) → Fin 2 → ℝ) (r d : (Fin 2 → ℝ) → ℝ) (E : (Fin 2 → ℝ) → W →L[ℂ] W) : Law (Fin 2) W := weak tubes (fun _ _ => 0) a r d (well Λ Q) E

/-- Hamilton's function with the lapse `pace`. -/
theorem ham_is (Λ Q : ℝ) (a : (Fin 2 → ℝ) → Fin 2 → ℝ) (r d : (Fin 2 → ℝ) → ℝ) (E : (Fin 2 → ℝ) → W →L[ℂ] W) (p q : Fin 2 → ℝ) :
    ham (total fun _ : Unit => times (law Λ Q a r d E) pace) p q = (q 0)⁻¹ * (-(2 * p 0 * p 1 * (q 1)⁻¹) + q 0 * p 0 ^ 2 / q 1 ^ 2 + well Λ Q q) := by
  rw [ham_total (fun _ : Unit => law Λ Q a r d E) fun _ => pace]
  simp only [Finset.univ_unique, Finset.sum_singleton, pace, ham, law, weak, Fin.sum_univ_two, tubes, if_true, one_ne_zero, if_false]
  ring

/-- The speeds of the two sizes with the lapse `pace`. -/
theorem speed_is (Λ Q : ℝ) (a : (Fin 2 → ℝ) → Fin 2 → ℝ) (r d : (Fin 2 → ℝ) → ℝ) (E : (Fin 2 → ℝ) → W →L[ℂ] W) (p q : Fin 2 → ℝ) (i : Fin 2) :
    speed (total fun _ : Unit => times (law Λ Q a r d E) pace) p q i = (q 0)⁻¹ * (tubes q i 0 * p 0 + tubes q i 1 * p 1) := by
  have : speed (total fun _ : Unit => times (law Λ Q a r d E) pace) p q i = speed (times (law Λ Q a r d E) pace) p q i := by
    simp only [speed, total, Finset.univ_unique, Finset.sum_singleton]
  rw [this, speed_times, pace]
  simp only [speed, law, weak, Fin.sum_univ_two, add_zero]

/-! ### The inside of a black hole as a history -/

/-- The length and the radius while the radius falls from `y` by one in each step. -/
noncomputable def sizes (M Q Λ y s : ℝ) : Fin 2 → ℝ := ![√(long M Q Λ (y - s)), y - s]

/-- The momenta that belong to them. -/
noncomputable def pushes (M Q Λ y s : ℝ) : Fin 2 → ℝ := ![(y - s) * √(long M Q Λ (y - s)), -1 + M / (y - s) + 2 / 3 * Λ * (y - s) ^ 2]

/-- The slope of the square of the length. -/
theorem long_moves (M Q Λ : ℝ) {Y : ℝ} (Y0 : Y ≠ 0) : HasDerivAt (long M Q Λ) (-(2 * M / Y ^ 2) + 2 * Q ^ 2 / Y ^ 3 + 2 * Λ * Y / 3) Y := by
  have a := (hasDerivAt_inv Y0).const_mul (2 * M)
  have b := ((hasDerivAt_pow 2 Y).inv (pow_ne_zero 2 Y0)).const_mul (Q ^ 2)
  have c := ((hasDerivAt_pow 2 Y).const_mul Λ).div_const 3
  refine (((a.sub_const 1).sub b).add c).congr_deriv ?_
  field_simp
  ring

/-- The slope of a function of the two sizes in a direction, from the slope along a line. -/
theorem hill_line {F : (Fin 2 → ℝ) → ℝ} {q : Fin 2 → ℝ} (d : DifferentiableAt ℝ F q) {i : Fin 2} {m : ℝ} (h : HasDerivAt (fun t : ℝ => F (q + t • along i)) m 0) : hill F q i = m := by
  have l : HasDerivAt (fun t : ℝ => q + t • along i) (along i) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (along i)).const_add q
  have d' : HasFDerivAt F (fderiv ℝ F q) (q + (0 : ℝ) • along i) := by rw [zero_smul, add_zero]; exact d.hasFDerivAt
  exact (d'.comp_hasDerivAt (0 : ℝ) l).unique h

/-- The slopes of Hamilton's function with the lapse `pace`. -/
theorem slope_is (Λ Q : ℝ) (a : (Fin 2 → ℝ) → Fin 2 → ℝ) (r d : (Fin 2 → ℝ) → ℝ) (E : (Fin 2 → ℝ) → W →L[ℂ] W) (p : Fin 2 → ℝ) {q : Fin 2 → ℝ} (hq : q ∈ inner) (i : Fin 2) :
    hill (ham (total fun _ : Unit => times (law Λ Q a r d E) pace) p) q i
      = if i = 0 then 2 * p 0 * p 1 / (q 0 ^ 2 * q 1) else 2 * p 0 * p 1 / (q 0 * q 1 ^ 2) - 2 * p 0 ^ 2 / q 1 ^ 3 + 2 * Λ * q 1 - 2 * Q ^ 2 / q 1 ^ 3 := by
  obtain ⟨X0, Y0⟩ := hq
  have e : ham (total fun _ : Unit => times (law Λ Q a r d E) pace) p = fun q => (q 0)⁻¹ * (-(2 * p 0 * p 1 * (q 1)⁻¹) + q 0 * p 0 ^ 2 / q 1 ^ 2 + well Λ Q q) := funext fun q => ham_is Λ Q a r d E p q
  have sm : ContDiffOn ℝ 1 (fun q : Fin 2 → ℝ => (q 0)⁻¹ * (-(2 * p 0 * p 1 * (q 1)⁻¹) + q 0 * p 0 ^ 2 / q 1 ^ 2 + well Λ Q q)) inner :=
    pace_smooth.mul (((contDiffOn_const.mul turned_smooth).neg.add (((first_smooth 0).mul contDiffOn_const).div ((first_smooth 1).pow 2) fun _ h => pow_ne_zero 2 h.2.ne')).add (well_smooth Λ Q))
  have df := (sm.contDiffAt (inner_open.mem_nhds ⟨X0, Y0⟩)).differentiableAt le_rfl
  rw [e]
  refine hill_line df ?_
  fin_cases i
  · have x : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 := (hasDerivAt_id _).const_add _
    have X0' : q 0 + 0 ≠ 0 := by rw [add_zero]; exact X0.ne'
    have f := (x.inv X0').mul (((x.mul_const (p 0 ^ 2)).div_const (q 1 ^ 2)).const_add (-(2 * p 0 * p 1 * (q 1)⁻¹)) |>.add (x.mul_const (-1 + Λ * q 1 ^ 2 + Q ^ 2 / q 1 ^ 2)))
    have g : (fun t : ℝ => (fun q : Fin 2 → ℝ => (q 0)⁻¹ * (-(2 * p 0 * p 1 * (q 1)⁻¹) + q 0 * p 0 ^ 2 / q 1 ^ 2 + well Λ Q q)) (q + t • along 0))
        = fun t => (q 0 + t)⁻¹ * (-(2 * p 0 * p 1 * (q 1)⁻¹) + (q 0 + t) * p 0 ^ 2 / q 1 ^ 2 + (q 0 + t) * (-1 + Λ * q 1 ^ 2 + Q ^ 2 / q 1 ^ 2)) := by
      funext t
      simp [well, along]
    have k : HasDerivAt (fun t : ℝ => (q 0 + t)⁻¹ * (-(2 * p 0 * p 1 * (q 1)⁻¹) + (q 0 + t) * p 0 ^ 2 / q 1 ^ 2 + (q 0 + t) * (-1 + Λ * q 1 ^ 2 + Q ^ 2 / q 1 ^ 2))) _ 0 := f
    rw [← g] at k
    refine k.congr_deriv ?_
    simp only [Fin.zero_eta, if_true, add_zero, Pi.add_apply, Pi.inv_apply]
    field_simp
    ring
  · have x : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 := (hasDerivAt_id _).const_add _
    have Y0' : q 1 + 0 ≠ 0 := by rw [add_zero]; exact Y0.ne'
    have Y2 : (q 1 + 0) ^ 2 ≠ 0 := pow_ne_zero 2 Y0'
    have f := ((((x.inv Y0').const_mul (2 * p 0 * p 1)).neg.add ((hasDerivAt_const (0 : ℝ) (q 0 * p 0 ^ 2)).div (x.pow 2) Y2)).add
      (((((x.pow 2).const_mul Λ).const_add (-1)).add ((hasDerivAt_const (0 : ℝ) (Q ^ 2)).div (x.pow 2) Y2)).const_mul (q 0))).const_mul (q 0)⁻¹
    have g : (fun t : ℝ => (fun q : Fin 2 → ℝ => (q 0)⁻¹ * (-(2 * p 0 * p 1 * (q 1)⁻¹) + q 0 * p 0 ^ 2 / q 1 ^ 2 + well Λ Q q)) (q + t • along 1))
        = fun t => (q 0)⁻¹ * (-(2 * p 0 * p 1 * (q 1 + t)⁻¹) + q 0 * p 0 ^ 2 / (q 1 + t) ^ 2 + q 0 * (-1 + Λ * (q 1 + t) ^ 2 + Q ^ 2 / (q 1 + t) ^ 2)) := by
      funext t
      simp [well, along]
    have k : HasDerivAt (fun t : ℝ => (q 0)⁻¹ * (-(2 * p 0 * p 1 * (q 1 + t)⁻¹) + q 0 * p 0 ^ 2 / (q 1 + t) ^ 2 + q 0 * (-1 + Λ * (q 1 + t) ^ 2 + Q ^ 2 / (q 1 + t) ^ 2))) _ 0 := f
    rw [← g] at k
    refine k.congr_deriv ?_
    simp only [Fin.mk_one, one_ne_zero, if_false, add_zero, Pi.pow_apply]
    push_cast
    field_simp
    ring

/-- **The inside of a black hole is a history of the equation**: it moves as Hamilton's function says. -/
theorem inside_moves (M Q Λ : ℝ) (a : (Fin 2 → ℝ) → Fin 2 → ℝ) (r d : (Fin 2 → ℝ) → ℝ) (E : (Fin 2 → ℝ) → W →L[ℂ] W) {y T : ℝ} (fits : ∀ s ∈ Icc 0 T, 0 < y - s ∧ 0 < long M Q Λ (y - s)) :
    Motion (total fun _ : Unit => times (law Λ Q a r d E) pace) T (sizes M Q Λ y) (pushes M Q Λ y) := by
  have back : ∀ s, HasDerivAt (fun s : ℝ => y - s) (-1) s := fun s => by simpa using (hasDerivAt_id s).const_sub y
  have len : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => √(long M Q Λ (y - s))) ((-(2 * M / (y - s) ^ 2) + 2 * Q ^ 2 / (y - s) ^ 3 + 2 * Λ * (y - s) / 3) * (-1) / (2 * √(long M Q Λ (y - s)))) s := fun s hs =>
    ((long_moves M Q Λ (fits s hs).1.ne').comp s (back s)).sqrt (fits s hs).2.ne'
  refine ⟨fun s hs i => ?_, fun s hs i => ?_⟩
  · obtain ⟨Y0, L0⟩ := fits s hs
    have X0 := Real.sqrt_pos.mpr L0
    have X2 := Real.sq_sqrt L0.le
    rw [speed_is]
    fin_cases i
    · refine (len s hs).congr_deriv ?_
      simp only [sizes, pushes, tubes, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, if_true, one_ne_zero, if_false]
      obtain ⟨X, hX⟩ : ∃ X, X = √(long M Q Λ (y - s)) := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = y - s := ⟨_, rfl⟩
      rw [← hX] at X0 X2 ⊢
      rw [← hY] at Y0 X2 ⊢
      have : X ^ 2 = 2 * M / Y - 1 - Q ^ 2 / Y ^ 2 + Λ * Y ^ 2 / 3 := X2
      field_simp at this ⊢
      linear_combination (-1 : ℝ) * this
    · refine (back s).congr_deriv ?_
      simp only [sizes, pushes, tubes, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, if_true, one_ne_zero, if_false]
      field_simp
      ring
  · obtain ⟨Y0, L0⟩ := fits s hs
    have X0 := Real.sqrt_pos.mpr L0
    have X2 := Real.sq_sqrt L0.le
    rw [slope_is Λ Q a r d E _ ⟨X0, Y0⟩]
    fin_cases i
    · refine ((back s).mul (len s hs)).congr_deriv ?_
      simp only [sizes, pushes, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, if_true]
      obtain ⟨X, hX⟩ : ∃ X, X = √(long M Q Λ (y - s)) := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = y - s := ⟨_, rfl⟩
      rw [← hX] at X0 X2 ⊢
      rw [← hY] at Y0 X2 ⊢
      have : X ^ 2 = 2 * M / Y - 1 - Q ^ 2 / Y ^ 2 + Λ * Y ^ 2 / 3 := X2
      field_simp at this ⊢
      linear_combination (-1 : ℝ) * this
    · have m := ((((hasDerivAt_inv Y0.ne').comp s (back s)).const_mul M).const_add (-1)).add (((back s).pow 2).const_mul (2 / 3 * Λ))
      refine m.congr_deriv ?_
      simp only [sizes, pushes, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero, if_false]
      obtain ⟨X, hX⟩ : ∃ X, X = √(long M Q Λ (y - s)) := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = y - s := ⟨_, rfl⟩
      rw [← hX] at X0 X2 ⊢
      rw [← hY] at Y0 X2 ⊢
      have : X ^ 2 = 2 * M / Y - 1 - Q ^ 2 / Y ^ 2 + Λ * Y ^ 2 / 3 := X2
      field_simp at this ⊢
      linear_combination (-1 : ℝ) * this

/-- Inside a black hole Hamilton's function is zero, as relativity asks. -/
theorem inside_rule (M Q Λ : ℝ) (a : (Fin 2 → ℝ) → Fin 2 → ℝ) (r d : (Fin 2 → ℝ) → ℝ) (E : (Fin 2 → ℝ) → W →L[ℂ] W) {y s : ℝ} (Y0 : 0 < y - s) (L0 : 0 < long M Q Λ (y - s)) :
    ham (total fun _ : Unit => times (law Λ Q a r d E) pace) (pushes M Q Λ y s) (sizes M Q Λ y s) = 0 := by
  have X0 := Real.sqrt_pos.mpr L0
  have X2 := Real.sq_sqrt L0.le
  rw [ham_is]
  simp only [sizes, pushes, well, Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨X, hX⟩ : ∃ X, X = √(long M Q Λ (y - s)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y - s := ⟨_, rfl⟩
  rw [← hX] at X0 X2 ⊢
  rw [← hY] at Y0 X2 ⊢
  have : X ^ 2 = 2 * M / Y - 1 - Q ^ 2 / Y ^ 2 + Λ * Y ^ 2 / 3 := X2
  field_simp at this ⊢
  linear_combination (1 : ℝ) * this

/-! ### Time -/

/-- All that has to be given beside the two sizes is smooth, and the energy of the content is self-adjoint. -/
structure Good (n : ℕ) (a : (Fin 2 → ℝ) → Fin 2 → ℝ) (r d : (Fin 2 → ℝ) → ℝ) (E : (Fin 2 → ℝ) → W →L[ℂ] W) : Prop where
  single : ∀ i, ContDiffOn ℝ (n + 2 : ℕ) (fun q => a q i) inner
  rest : ContDiffOn ℝ (n + 1 : ℕ) r inner
  loss : ContDiffOn ℝ (n + 1 : ℕ) d inner
  energy : ContDiffOn ℝ (n + 1 : ℕ) E inner
  self : ∀ q ∈ inner, ∀ u v, ⟪E q u, v⟫_ℂ = ⟪u, E q v⟫_ℂ

theorem law_fine {n : ℕ} {a : (Fin 2 → ℝ) → Fin 2 → ℝ} {r d : (Fin 2 → ℝ) → ℝ} {E : (Fin 2 → ℝ) → W →L[ℂ] W} (o : Good n a r d E) (Λ Q : ℝ) : Fine inner n tubes (fun _ _ => 0) a r d (well Λ Q) E where
  metric := tubes_smooth
  even q _ := tubes_even q
  shift _ := contDiffOn_const
  single := o.single
  rest := o.rest
  loss := o.loss
  V := well_smooth Λ Q
  energy := o.energy

/-- **Time inside every black hole, in every state.** The energy `E` of the content can depend on the two sizes in any smooth way. Take the inside of a black hole with any mass `M`, any charge `Q` and any cosmological constant `Λ`, from the radius `y` to the radius `y - T`. There is a packet along it, for any width at the start. Take any state that obeys the equation where the sizes are positive. What it says about the content along this history follows Schrödinger's equation with the energy `E / √(2M/Y - 1 - Q²/Y² + Λ Y²/3)` for each step of the radius `Y`. -/
theorem inside_time [CompleteSpace W] {n : ℕ} {a : (Fin 2 → ℝ) → Fin 2 → ℝ} {r d : (Fin 2 → ℝ) → ℝ} {E : (Fin 2 → ℝ) → W →L[ℂ] W} (o : Good n a r d E) (M Q Λ : ℝ) {y T : ℝ} (T0 : 0 ≤ T) (fits : ∀ s ∈ Icc 0 T, 0 < y - s ∧ 0 < long M Q Λ (y - s))
    {N₀ : Fin 2 → Fin 2 → ℂ} (even₀ : ∀ i j, N₀ i j = N₀ j i) (wide : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (N₀ i j).im * x j) :
    ∃ N c A, N 0 = N₀ ∧ c 0 = 1 ∧ (∀ s, c s ≠ 0) ∧ A 0 = 0 ∧ (∃ R₀, 0 < R₀ ∧ ∀ R, 0 < R → R ≤ R₀ → tube T R (sizes M Q Λ y) ⊆ inner) ∧
      ∀ R, 0 < R → tube T R (sizes M Q Λ y) ⊆ inner → ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves inner K tubes (fun _ _ => 0) a r d (well Λ Q) E Ψ Ψ₁ Ψ₂ →
        ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ l : List (Fin 2), l.length ≤ n + 2 → ‖beside K R (sizes M Q Λ y) (pushes M Q Λ y) N c A Ψ s l‖ ≤ B) → ∀ m, (∀ s ∈ Icc 0 T, weight K R (sizes M Q Λ y) N c Ψ s ≤ m) →
        ∀ φ : ℝ → W, ContinuousOn φ (Icc 0 T) → (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • ((√(long M Q Λ (y - s)))⁻¹ • E (sizes M Q Λ y s)) (φ s))) s) → φ 0 = told K R (sizes M Q Λ y) (pushes M Q Λ y) N c A Ψ 0 →
          ∀ t ∈ Icc 0 T, ‖told K R (sizes M Q Λ y) (pushes M Q Λ y) N c A Ψ t - φ t‖ ≤ D / √K * B + D / √K ^ (n + 1) * m := by
  have inside : ∀ s ∈ Icc 0 T, sizes M Q Λ y s ∈ inner := fun s hs => ⟨Real.sqrt_pos.mpr (fits s hs).2, (fits s hs).1⟩
  obtain ⟨N, c, A, N0, c0, cn, A0, -, near, h⟩ := Wholestory.places_time (X := Unit) (C := fun _ => law Λ Q a r d E) (N := fun _ => pace) inner_open (fun _ => weak_smooth inner_open (law_fine o Λ Q)) (fun _ => o.self) (fun _ => pace_smooth) T0 (inside_moves M Q Λ a r d E fits) inside even₀ wide
  refine ⟨N, c, A, N0, c0, cn, A0, near, fun R R0 hR => ?_⟩
  obtain ⟨D, D0, h⟩ := h R R0 hR
  refine ⟨D, D0, fun K K1 Ψ Ψ₁ Ψ₂ so B B0 hB m hm φ cφ dφ start => ?_⟩
  refine (h K K1 Ψ so.cont (fun _ => strong_weak inner_open (Historywave.tube (inside_moves M Q Λ a r d E fits).cont) hR (law_fine o Λ Q).fit so) B B0 hB m hm).1 φ cφ (fun s hs => ?_) start
  have e : ∑ x : Unit, pace (sizes M Q Λ y s) • (law Λ Q a r d E).energy (sizes M Q Λ y s) = (√(long M Q Λ (y - s)))⁻¹ • E (sizes M Q Λ y s) := by
    rw [Finset.univ_unique, Finset.sum_singleton]
    rfl
  rw [e]
  exact dφ s hs

/-- **A body at rest inside a black hole gets older by the time of relativity**, in every state. The body has a fixed energy `H` of its own. When the radius has fallen from `y` to `y - t`, what the state says about the body is, up to the error, what it says at the start after the time `∫ dY / √(2M/Y - 1 - Q²/Y² + Λ Y²/3)`. -/
theorem inside_age [CompleteSpace W] {n : ℕ} {a : (Fin 2 → ℝ) → Fin 2 → ℝ} {r d : (Fin 2 → ℝ) → ℝ} {H : W →L[ℂ] W} (o : Good n a r d fun _ => H) (M Q Λ : ℝ) {y T : ℝ} (T0 : 0 ≤ T) (fits : ∀ s ∈ Icc 0 T, 0 < y - s ∧ 0 < long M Q Λ (y - s))
    {N₀ : Fin 2 → Fin 2 → ℂ} (even₀ : ∀ i j, N₀ i j = N₀ j i) (wide : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (N₀ i j).im * x j) :
    ∃ N c A, N 0 = N₀ ∧ c 0 = 1 ∧ (∀ s, c s ≠ 0) ∧ A 0 = 0 ∧ (∃ R₀, 0 < R₀ ∧ ∀ R, 0 < R → R ≤ R₀ → tube T R (sizes M Q Λ y) ⊆ inner) ∧
      ∀ R, 0 < R → tube T R (sizes M Q Λ y) ⊆ inner → ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves inner K tubes (fun _ _ => 0) a r d (well Λ Q) (fun _ => H) Ψ Ψ₁ Ψ₂ →
        ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ l : List (Fin 2), l.length ≤ n + 2 → ‖beside K R (sizes M Q Λ y) (pushes M Q Λ y) N c A Ψ s l‖ ≤ B) → ∀ m, (∀ s ∈ Icc 0 T, weight K R (sizes M Q Λ y) N c Ψ s ≤ m) →
        ∀ t ∈ Icc 0 T, ‖told K R (sizes M Q Λ y) (pushes M Q Λ y) N c A Ψ t
            - NormedSpace.exp ℂ (-(Complex.I * ((∫ s in (0 : ℝ)..t, (√(long M Q Λ (y - s)))⁻¹ : ℝ) : ℂ)) • H) (told K R (sizes M Q Λ y) (pushes M Q Λ y) N c A Ψ 0)‖ ≤ D / √K * B + D / √K ^ (n + 1) * m := by
  obtain ⟨N, c, A, N0, c0, cn, A0, near, h⟩ := inside_time o M Q Λ T0 fits even₀ wide
  refine ⟨N, c, A, N0, c0, cn, A0, near, fun R R0 hR => ?_⟩
  obtain ⟨D, D0, h⟩ := h R R0 hR
  refine ⟨D, D0, fun K K1 Ψ Ψ₁ Ψ₂ so B B0 hB m hm t ht => ?_⟩
  have cr : ContinuousOn (fun s => (√(long M Q Λ (y - s)))⁻¹) (Icc 0 T) := fun s hs =>
    (((((long_moves M Q Λ (fits s hs).1.ne').continuousAt.comp' (f := fun s : ℝ => y - s) (by fun_prop)).sqrt).inv₀ (Real.sqrt_pos.mpr (fits s hs).2).ne')).continuousWithinAt
  obtain ⟨φ, φ0, cφ, dφ, is⟩ := Gravitytime.older (X := Unit) (H := fun _ => H) (fun _ _ => Commute.refl H) T0 (r := fun _ s => (√(long M Q Λ (y - s)))⁻¹) (fun _ => cr) (told K R (sizes M Q Λ y) (pushes M Q Λ y) N c A Ψ 0)
  have e := is t ht
  simp only [Finset.univ_unique, Finset.noncommProd_singleton] at e
  rw [← e]
  refine h K K1 Ψ Ψ₁ Ψ₂ so B B0 hB m hm φ cφ (fun s hs => ?_) φ0 t ht
  have := dφ s hs
  rwa [Finset.univ_unique, Finset.sum_singleton] at this

/-! ### Every history has a mass -/

/-- **The mass** that belongs to a length, a radius and their momenta. -/
noncomputable def mass (Λ Q : ℝ) (p q : Fin 2 → ℝ) : ℝ := (q 1 + p 0 ^ 2 / q 1 + Q ^ 2 / q 1 - Λ * q 1 ^ 3 / 3) / 2

/-- For the inside of the black hole with the mass `M` this number is `M`. -/
theorem mass_is (M Q Λ : ℝ) {y s : ℝ} (Y0 : 0 < y - s) (L0 : 0 < long M Q Λ (y - s)) : mass Λ Q (pushes M Q Λ y s) (sizes M Q Λ y s) = M := by
  have X2 := Real.sq_sqrt L0.le
  simp only [mass, sizes, pushes, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  rw [X2, long]
  field_simp
  ring

/-- The slope of Hamilton's function along the length, with the lapse one. -/
theorem slope_one (Λ Q : ℝ) (a : (Fin 2 → ℝ) → Fin 2 → ℝ) (r d : (Fin 2 → ℝ) → ℝ) (E : (Fin 2 → ℝ) → W →L[ℂ] W) (p : Fin 2 → ℝ) {q : Fin 2 → ℝ} (hq : q ∈ inner) :
    hill (ham (law Λ Q a r d E) p) q 0 = p 0 ^ 2 / q 1 ^ 2 + (-1 + Λ * q 1 ^ 2 + Q ^ 2 / q 1 ^ 2) := by
  have e : ham (law Λ Q a r d E) p = fun q => -(2 * p 0 * p 1 * (q 1)⁻¹) + q 0 * p 0 ^ 2 / q 1 ^ 2 + well Λ Q q := by
    funext q
    simp only [ham, law, weak, Fin.sum_univ_two, tubes, if_true, one_ne_zero, if_false]
    ring
  have sm : ContDiffOn ℝ 1 (fun q : Fin 2 → ℝ => -(2 * p 0 * p 1 * (q 1)⁻¹) + q 0 * p 0 ^ 2 / q 1 ^ 2 + well Λ Q q) inner :=
    ((contDiffOn_const.mul turned_smooth).neg.add (((first_smooth 0).mul contDiffOn_const).div ((first_smooth 1).pow 2) fun _ h => pow_ne_zero 2 h.2.ne')).add (well_smooth Λ Q)
  rw [e]
  refine hill_line ((sm.contDiffAt (inner_open.mem_nhds hq)).differentiableAt le_rfl) ?_
  have x : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 := (hasDerivAt_id _).const_add _
  have f := (((x.mul_const (p 0 ^ 2)).div_const (q 1 ^ 2)).const_add (-(2 * p 0 * p 1 * (q 1)⁻¹))).add (x.mul_const (-1 + Λ * q 1 ^ 2 + Q ^ 2 / q 1 ^ 2))
  have g : (fun t : ℝ => (fun q : Fin 2 → ℝ => -(2 * p 0 * p 1 * (q 1)⁻¹) + q 0 * p 0 ^ 2 / q 1 ^ 2 + well Λ Q q) (q + t • along 0))
      = fun t => -(2 * p 0 * p 1 * (q 1)⁻¹) + (q 0 + t) * p 0 ^ 2 / q 1 ^ 2 + (q 0 + t) * (-1 + Λ * q 1 ^ 2 + Q ^ 2 / q 1 ^ 2) := by
    funext t
    simp [well, along]
  have k : HasDerivAt (fun t : ℝ => -(2 * p 0 * p 1 * (q 1)⁻¹) + (q 0 + t) * p 0 ^ 2 / q 1 ^ 2 + (q 0 + t) * (-1 + Λ * q 1 ^ 2 + Q ^ 2 / q 1 ^ 2)) _ 0 := f
  rw [← g] at k
  exact k.congr_deriv (by ring)

/-- The speed of the radius, with the lapse one. -/
theorem speed_one (Λ Q : ℝ) (a : (Fin 2 → ℝ) → Fin 2 → ℝ) (r d : (Fin 2 → ℝ) → ℝ) (E : (Fin 2 → ℝ) → W →L[ℂ] W) (p q : Fin 2 → ℝ) : speed (law Λ Q a r d E) p q 1 = -((q 1)⁻¹ * p 0) := by
  simp [speed, law, weak, Fin.sum_univ_two, tubes]

/-- **Every history of the two sizes has a mass that does not change.** The lapse is one here, so the parameter is the time of a body at rest. -/
theorem mass_kept (Λ Q : ℝ) {a : (Fin 2 → ℝ) → Fin 2 → ℝ} {r d : (Fin 2 → ℝ) → ℝ} {E : (Fin 2 → ℝ) → W →L[ℂ] W} {T : ℝ} {q₀ p : ℝ → Fin 2 → ℝ} (y : Motion (law Λ Q a r d E) T q₀ p) (inside : ∀ s ∈ Icc 0 T, q₀ s ∈ inner) :
    ∀ s ∈ Icc 0 T, mass Λ Q (p s) (q₀ s) = mass Λ Q (p 0) (q₀ 0) := by
  have dm : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => mass Λ Q (p s) (q₀ s)) 0 s := fun s hs => by
    have Y0 := (inside s hs).2
    have q' := y.goes s hs 1
    have p' := y.pushed s hs 0
    rw [speed_one] at q'
    rw [slope_one Λ Q a r d E (p s) (inside s hs)] at p'
    have m := ((((q'.add ((p'.pow 2).div q' Y0.ne')).add ((hasDerivAt_const s (Q ^ 2)).div q' Y0.ne')).sub (((q'.pow 3).const_mul Λ).div_const 3)).div_const 2)
    refine m.congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring
  exact constant_of_has_deriv_right_zero (fun s hs => (dm s hs).continuousAt.continuousWithinAt) fun s hs => (dm s (Ico_subset_Icc_self hs)).hasDerivWithinAt

/-- **The radius moves as in the black hole with this mass**: the square of its speed in the time of a body at rest is `2M/Y - 1 - Q²/Y² + Λ Y²/3`. -/
theorem radius_moves (Λ Q : ℝ) {a : (Fin 2 → ℝ) → Fin 2 → ℝ} {r d : (Fin 2 → ℝ) → ℝ} {E : (Fin 2 → ℝ) → W →L[ℂ] W} (p : Fin 2 → ℝ) {q : Fin 2 → ℝ} (hq : q ∈ inner) :
    speed (law Λ Q a r d E) p q 1 ^ 2 = long (mass Λ Q p q) Q Λ (q 1) := by
  have Y0 := hq.2
  rw [speed_one, long, mass]
  field_simp
  ring

#print axioms inner_open
#print axioms first_smooth
#print axioms turned_smooth
#print axioms pace_smooth
#print axioms tubes_smooth
#print axioms well_smooth
#print axioms tubes_even
#print axioms ham_is
#print axioms speed_is
#print axioms long_moves
#print axioms hill_line
#print axioms slope_is
#print axioms inside_moves
#print axioms inside_rule
#print axioms law_fine
#print axioms inside_time
#print axioms inside_age
#print axioms mass_is
#print axioms slope_one
#print axioms speed_one
#print axioms mass_kept
#print axioms radius_moves
end Chargedhole
