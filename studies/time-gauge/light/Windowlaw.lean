import Sizewindow

/- **The law of a universe in which size and matter act on each other.** In the universe the energy of the size is `-2 m` at the level `m`, and the matter has its own law `R` and a constant energy `e`. The energy `moved i B` between size and matter is added. States in the window from the level `i` on stay in the window, and they follow the law of the window, up to the turning of a phase (`agree`). A solution of the equation without time in the window gives a solution in the universe, whose whole energy is zero (`placed`). -/
namespace Windowlaw
open ContinuousLinearMap
open scoped InnerProductSpace
open OneTime (turn turn_add)
open Waveclocks (Field energy beside)
open Asklight (acts)
open Lightclock (Timeless)
open Inlight (Evolves)
open Populated (sizes)
open Anymatter (floor floors)
open Strongstate (later)
open Lawstands (Goes goes_of)
open Sizewindow

section moving
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- A path that is seen backwards through a law. -/
theorem seen_back {D : W → W} {t : ℝ} (hR : ∀ w, HasDerivAt (fun s => (R s).symm w) (D w) t) {x : ℝ → W} {x' : W} (hx : HasDerivAt x x' t) : HasDerivAt (fun s => (R s).symm (x s)) (D (x t) + (R t).symm x') t := by
  have a := hR (x t)
  have b : HasDerivAt (fun s => (s - t) • (R s).symm x') ((R t).symm x') t := by
    refine (((hasDerivAt_id t).sub_const t).smul (hR x')).congr_deriv ?_
    simp
  have c : HasDerivAt (fun s => (R s).symm (x s - x t - (s - t) • x')) 0 t := by
    rw [hasDerivAt_iff_isLittleO] at hx ⊢
    refine (hx.norm_left.congr_left fun s => ?_).of_norm_left
    simp only [sub_self, zero_smul, map_zero, sub_zero, smul_zero, LinearIsometryEquiv.norm_map]
  refine (((a.add b).add c).congr_deriv (add_zero _)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  show (R s).symm (x s) = (R s).symm (x t) + (s - t) • (R s).symm x' + (R s).symm (x s - x t - (s - t) • x')
  have e : (R s).symm ((s - t) • x') = (s - t) • (R s).symm x' := (R s).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ |>.map_smul _ _
  rw [map_sub, map_sub, e]
  abel

end moving

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {C : ℕ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {h : W →L[ℂ] W} {B : Win C W →L[ℂ] Win C W} {Q : ℝ → Win C W ≃ₗᵢ[ℂ] Win C W} {P : ℝ → Field Unit W ≃ₗᵢ[ℂ] Field Unit W} {e : ℝ} {i : ℕ}

/-- The window without the energy `B`, seen backwards in the universe. -/
theorem into_back (e : ℝ) (i : ℕ) (t : ℝ) (v : Win C W) : (sizes (later e R) t).symm (turn ((2 * i - e) * t) • into i v) = ∑ j : Fin (C + 1), floor (i + j) (turn ((-2 * (j : ℕ) : ℝ) * t) • (R t).symm (v j)) := by
  rw [map_smul, into_at, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Zeroenergy.size_back, smul_smul, ← turn_add, map_smul]
  congr 2
  push_cast
  ring

/-- **In the window the universe follows the law of the window.** `Q` is the law that belongs to the energy `whole h B` of the window. `P` is the law of size and matter in the universe with the energy `moved i B` between them. -/
theorem agree (group : ∀ s t w, R (s + t) w = R s (R t w)) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (startQ : ∀ v, Q 0 v = v) (hQ : Bodycourse.Law Q (whole h B)) (hP : Evolves (sizes (later e R)) P fun _ => moved i B) (v : Win C W) (t : ℝ) : P t (into i v) = turn ((2 * i - e) * t) • into i (Q t v) := by
  set y : ℝ → Field Unit W := fun t => (sizes (later e R) t).symm (turn ((2 * i - e) * t) • into i (Q t v)) with hy
  have goes : Goes (sizes (later e R)) (fun _ => moved i B) y := fun t => by
    have each : ∀ j : Fin (C + 1), HasDerivAt (fun t => floor (i + j) (turn ((-2 * (j : ℕ) : ℝ) * t) • (R t).symm (Q t v j))) (floor (i + j) (turn ((-2 * (j : ℕ) : ℝ) * t) • (R t).symm (-Complex.I • B (Q t v) j))) t := fun j => by
      have x : HasDerivAt (fun t => Q t v j) (-Complex.I • whole h B (Q t v) j) t := ((spot (W := W) j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hQ v t)
      have s := (Anyroom.turn_moves (-2 * (j : ℕ) : ℝ) t).smul (seen_back (fun w => hh w t) x)
      refine (((floor (Q := W) (i + j)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t s).congr_deriv ?_
      show floor (i + j) _ = _
      congr 1
      rw [whole_at]
      simp only [map_add, map_smul, smul_add, smul_smul]
      module
    have all := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => each j
    simp only [hy, into_back]
    refine all.congr_deriv ?_
    have k : ∀ w : Win C W, (∑ j : Fin (C + 1), floor (i + j) (turn ((-2 * (j : ℕ) : ℝ) * t) • (R t).symm (-Complex.I • w j))) = -Complex.I • (sizes (later e R) t).symm (turn ((2 * i - e) * t) • into i w) := fun w => by
      rw [into_back, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, map_smul, map_smul, smul_comm]
    rw [k, ← into_back e]
    simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, moved_into]
  have zero : ∀ w, R 0 w = w := fun w => (R 0).injective (by rw [← group, add_zero])
  have start : (sizes (later e R) 0).symm (P 0 (into i v)) = y 0 := by
    rw [hP.start, LinearIsometryEquiv.symm_apply_apply, hy]
    show _ = (sizes (later e R) 0).symm (turn ((2 * i - e) * 0) • into i (Q 0 v))
    rw [startQ, mul_zero, show turn 0 = 1 by simp [turn], one_smul]
    refine (sizes (later e R) 0).injective ?_
    rw [LinearIsometryEquiv.apply_symm_apply, Alwaysmoves.law_start fun w => by rw [Strongstate.later_at, zero]; simp [turn]]
  have m := (goes_of hP (into i v)).meet hP.sym goes start t
  exact (sizes (later e R) t).symm.injective m

theorem agree_back (h' : ∀ v t, P t (into i v) = turn ((2 * i - e) * t) • into i (Q t v)) (v : Win C W) (t : ℝ) : (P t).symm (into i v) = turn (-(2 * i - e) * t) • into i ((Q t).symm v) := by
  apply (P t).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, h', LinearIsometryEquiv.apply_symm_apply, smul_smul, ← turn_add]
  have : (2 * (i : ℝ) - e) * t + -(2 * i - e) * t = 0 := by ring
  rw [this, show turn 0 = 1 by simp [turn], one_smul]

/-- The interaction with light is the same in the window and in the universe. -/
theorem acts_into {κ : Type*} [Fintype κ] (c : κ → ℂ) (d : W →L[ℂ] W) (i : ℕ) (Φ : (κ →₀ ℕ) → Win C W) (n : κ →₀ ℕ) : acts (fun k => c k • beside (κ := Unit) d) (fun n => into i (Φ n)) n = into i (acts (fun k => c k • mat 1 d) Φ n) := by
  have one : (1 : Matrix (Fin (C + 1)) (Fin (C + 1)) ℂ).conjTranspose = 1 := Matrix.conjTranspose_one
  simp only [acts, map_sum, map_add, map_smul, LinearIsometryEquiv.map_smulₛₗ, smul_apply, Atomlight.beside_star, mat_star, one, into_does]

/-- **The energy of the whole is zero.** `Φ` solves the equation without time in the window, with the energy `E`. The window is put at the level `i`, and the matter has a further constant energy `e = 2 i - E`. Then light, matter and size together solve the equation without time in the universe with the energy zero. Size and matter act on each other through `moved i B`, which is a part of the law `P`. -/
theorem placed {κ : Type*} [Fintype κ] {f : κ → ℝ} {E : ℝ} {c : κ → ℂ} {d : W →L[ℂ] W} {Φ : (κ →₀ ℕ) → Win C W} (h' : ∀ v t, P t (into i v) = turn ((2 * i - e) * t) • into i (Q t v)) (true_ : Timeless f Q (fun k => c k • mat 1 d) E Φ) (fits : e = 2 * i - E) : Timeless f P (fun k => c k • beside d) 0 fun n => into i (Φ n) := fun n s => by
  have a := ((into (C := C) (W := W) i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (true_ n s)
  have b : ∀ (s : ℝ) (w : Win C W), turn ((energy f n - 0) * s) • (P s).symm (into i w) = into i (turn ((energy f n - E) * s) • (Q s).symm w) := fun s w => by
    rw [agree_back h', map_smul, smul_smul, ← turn_add, fits]
    congr 2
    ring
  simp only [acts_into, b]
  refine a.congr_deriv ?_
  exact map_smul (into (C := C) (W := W) i) _ _

/-- What is found at a light is the same in the window and in the universe. -/
theorem seen_into {κ : Type*} [Fintype κ] {Φ : (κ →₀ ℕ) → Win C W} (adds : Summable fun n => ‖Φ n‖ ^ 2) (i : ℕ) (z : κ → ℂ) : Asklight.seen (fun n => into i (Φ n)) z = into i (Asklight.seen Φ z) := by
  have a := (Asklight.seen_sum adds z).mapL (into (C := C) (W := W) i)
  simp only [map_smul] at a
  exact a.tsum_eq

/-- **A change of the state is as large in the universe as in the window.** -/
theorem step_into (i : ℕ) (a b : Win C W) : ‖Friedmann.step (into i a) (into i a) - Friedmann.step (into i b) (into i b)‖ = ‖Friedmann.step a a - Friedmann.step b b‖ := by
  have one : ‖into (C := C) (W := W) i‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun w => by rw [into_norm, one_mul]
  have lift : ∀ a : Win C W, Friedmann.step (into i a) (into i a) = into i ∘L Friedmann.step a a ∘L adjoint (into i) := fun a => by
    ext1 x
    rw [comp_apply, comp_apply, Friedmann.step_at, Friedmann.step_at, adjoint_inner_right, map_smul]
  rw [lift, lift, ← comp_sub, ← sub_comp]
  set T := Friedmann.step a a - Friedmann.step b b
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun x => ?_) (opNorm_le_bound _ (norm_nonneg _) fun w => ?_)
  · have a := le_opNorm (adjoint (into (C := C) (W := W) i)) x
    rw [LinearIsometryEquiv.norm_map] at a
    rw [comp_apply, comp_apply, into_norm]
    refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (a.trans ?_) (norm_nonneg _))
    exact mul_le_of_le_one_left (norm_nonneg _) one
  · have a := le_opNorm (into i ∘L T ∘L adjoint (into i)) (into i w)
    rwa [comp_apply, comp_apply, into_undo, into_norm, into_norm] at a

#print axioms seen_back
#print axioms into_back
#print axioms agree
#print axioms agree_back
#print axioms acts_into
#print axioms placed
#print axioms seen_into
#print axioms step_into
end Windowlaw
