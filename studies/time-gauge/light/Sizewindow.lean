import Atomintime

/- **A window of neighbouring sizes.** The universe has sizes with the levels `0, 1, 2, ...`. Here only `C + 1` neighbouring levels are used, from the level `i` on. Matter together with the size in the window is `Win C W`: it has one state of the matter for each place `j` in the window, and it has finitely many levels if the matter has. `into i` puts the window at the level `i` into the universe. An operator `mat K X` acts on the places by the matrix `K` and on the matter by `X`, at the same time. -/
namespace Sizewindow
open ContinuousLinearMap
open scoped InnerProductSpace
open Waveclocks (Field beside)
open Anymatter (floor floors floor_does floor_back)
open OneTime (turn)

/-- Matter and size, where the size has one of `C + 1` neighbouring levels. -/
abbrev Win (C : ℕ) (W : Type*) := PiLp 2 fun _ : Fin (C + 1) => W

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {C : ℕ}

/-- The state of the matter at the place `j` of the window. -/
noncomputable def spot (j : Fin (C + 1)) : Win C W →L[ℂ] W := PiLp.proj 2 (fun _ => W) j

omit [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
theorem win_ext {v w : Win C W} (h : ∀ j, v j = w j) : v = w := PiLp.ext h

theorem spot_at (j : Fin (C + 1)) (v : Win C W) : spot j v = v j := rfl

/-- **An operator that acts on size and matter at the same time**: on the places of the window by the matrix `K`, and on the matter by `X`. -/
noncomputable def mat (K : Matrix (Fin (C + 1)) (Fin (C + 1)) ℂ) (X : W →L[ℂ] W) : Win C W →L[ℂ] Win C W :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ => W).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi fun j => ∑ j', K j j' • (X ∘L spot j')

theorem mat_at (K : Matrix (Fin (C + 1)) (Fin (C + 1)) ℂ) (X : W →L[ℂ] W) (v : Win C W) (j : Fin (C + 1)) : mat K X v j = ∑ j', K j j' • X (v j') := by
  show (∑ j', K j j' • (X ∘L spot j')) v = _
  rw [sum_apply]
  rfl

theorem mat_one (X : W →L[ℂ] W) (v : Win C W) (j : Fin (C + 1)) : mat 1 X v j = X (v j) := by
  rw [mat_at, Finset.sum_eq_single j (fun j' _ h => by rw [Matrix.one_apply_ne h.symm, zero_smul]) fun h => absurd (Finset.mem_univ j) h, Matrix.one_apply_eq, one_smul]

theorem mat_diag (c : Fin (C + 1) → ℂ) (X : W →L[ℂ] W) (v : Win C W) (j : Fin (C + 1)) : mat (Matrix.diagonal c) X v j = c j • X (v j) := by
  rw [mat_at, Finset.sum_eq_single j (fun j' _ h => by rw [Matrix.diagonal_apply_ne _ h.symm, zero_smul]) fun h => absurd (Finset.mem_univ j) h, Matrix.diagonal_apply_eq]

theorem win_inner (v w : Win C W) : ⟪v, w⟫_ℂ = ∑ j, ⟪v j, w j⟫_ℂ := PiLp.inner_apply v w

omit [InnerProductSpace ℂ W] in
theorem win_norm (v : Win C W) : ‖v‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ v

variable [CompleteSpace W]

theorem mat_star (K : Matrix (Fin (C + 1)) (Fin (C + 1)) ℂ) (X : W →L[ℂ] W) : adjoint (mat K X) = mat K.conjTranspose (adjoint X) := by
  refine ((eq_adjoint_iff _ _).mpr fun v w => ?_).symm
  simp only [win_inner, mat_at, sum_inner, inner_sum, inner_smul_left, inner_smul_right, adjoint_inner_left, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [RCLike.star_def, Complex.conj_conj]

theorem mat_sym {K : Matrix (Fin (C + 1)) (Fin (C + 1)) ℂ} (hK : K.conjTranspose = K) {X : W →L[ℂ] W} (sym : adjoint X = X) : adjoint (mat K X) = mat K X := by rw [mat_star, hK, sym]

/-- The energies `-2 j` of the places in the window. -/
noncomputable def places (C : ℕ) : Matrix (Fin (C + 1)) (Fin (C + 1)) ℂ := Matrix.diagonal fun j => ((-2 * (j : ℕ) : ℝ) : ℂ)

theorem places_sym : (places C).conjTranspose = places C := by
  rw [places, Matrix.diagonal_conjTranspose]
  exact congrArg Matrix.diagonal (funext fun j => Complex.conj_ofReal _)

/-- **The energy of size and matter in the window.** The matter has the energy `h`, the place `j` has the energy `-2 j`, and `B` is the energy with which size and matter act on each other. -/
noncomputable def whole (h : W →L[ℂ] W) (B : Win C W →L[ℂ] Win C W) : Win C W →L[ℂ] Win C W := mat 1 h + mat (places C) 1 + B

omit [CompleteSpace W] in
theorem whole_at (h : W →L[ℂ] W) (B : Win C W →L[ℂ] Win C W) (v : Win C W) (j : Fin (C + 1)) : whole h B v j = h (v j) + ((-2 * (j : ℕ) : ℝ) : ℂ) • v j + B v j := by
  show (mat 1 h v + mat (places C) 1 v + B v) j = _
  rw [PiLp.add_apply, PiLp.add_apply, mat_one, places, mat_diag, one_apply]

theorem whole_sym {h : W →L[ℂ] W} (self : adjoint h = h) {B : Win C W →L[ℂ] Win C W} (symB : adjoint B = B) : adjoint (whole h B) = whole h B := by
  have one : adjoint (1 : W →L[ℂ] W) = 1 := star_one _
  rw [whole, map_add, map_add, mat_sym (Matrix.conjTranspose_one) self, mat_sym places_sym one, symB]

/-- **The window in the universe**: the place `j` is the level `i + j` of the size. -/
noncomputable def into (i : ℕ) : Win C W →L[ℂ] Field Unit W := ∑ j : Fin (C + 1), floor (i + j) ∘L spot j

theorem into_at (i : ℕ) (v : Win C W) : into i v = ∑ j : Fin (C + 1), floor (i + j) (v j) := by
  rw [into, sum_apply]
  rfl

theorem into_inner (i : ℕ) (v w : Win C W) : ⟪into i v, into i w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [into_at, into_at, win_inner, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum, Finset.sum_eq_single j (fun j' _ h => ?_) fun h => absurd (Finset.mem_univ j) h]
  · exact Weakuniverse.floor_inner _ _ _
  · rw [(floors (fun _ => LinearIsometryEquiv.refl ℂ W) 0).apart, if_neg fun e => h (Fin.ext (by omega))]

theorem into_norm (i : ℕ) (v : Win C W) : ‖into i v‖ = ‖v‖ := by
  have a := into_inner i v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at a
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast a)

theorem into_undo (i : ℕ) (v : Win C W) : adjoint (into i) (into i v) = v :=
  ext_inner_left ℂ fun w => by rw [adjoint_inner_right, into_inner]

/-- What is done to the matter alone is the same in the window and in the universe. -/
theorem into_does (i : ℕ) (d : W →L[ℂ] W) (v : Win C W) : beside (κ := Unit) d (into i v) = into i (mat 1 d v) := by
  rw [into_at, into_at, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [floor_does, mat_one]

/-- **The energy `B` between size and matter, moved to the level `i`.** At levels outside the window it does nothing. -/
noncomputable def moved (i : ℕ) (B : Win C W →L[ℂ] Win C W) : Field Unit W →L[ℂ] Field Unit W := into i ∘L B ∘L adjoint (into i)

theorem moved_into (i : ℕ) (B : Win C W →L[ℂ] Win C W) (v : Win C W) : moved i B (into i v) = into i (B v) := by
  rw [moved, comp_apply, comp_apply, into_undo]

theorem moved_sym (i : ℕ) {B : Win C W →L[ℂ] Win C W} (sym : adjoint B = B) : adjoint (moved i B) = moved i B := by
  rw [moved, adjoint_comp, adjoint_comp, adjoint_adjoint, sym, comp_assoc]

#print axioms win_ext
#print axioms spot_at
#print axioms mat_at
#print axioms mat_one
#print axioms mat_diag
#print axioms win_inner
#print axioms win_norm
#print axioms mat_star
#print axioms mat_sym
#print axioms places_sym
#print axioms whole_at
#print axioms whole_sym
#print axioms into_at
#print axioms into_inner
#print axioms into_norm
#print axioms into_undo
#print axioms into_does
#print axioms moved_into
#print axioms moved_sym
end Sizewindow
