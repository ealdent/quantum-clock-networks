import Nochoice
import Dicke
import Began

/- **Examples of universes that do change.** They satisfy everything that the theorems on the previous pages ask for, with as many clocks and moments as one likes. The first has two energies. The second is never twice in the same state, and its states at different outside times have nothing in common. -/
namespace Changing
open scoped InnerProductSpace ComplexConjugate
open Overall Histories Anyhow Accord OneTime Dicke

/-- The movement of `N` atoms with two levels. -/
noncomputable def turnover (N : ℕ) (ω t : ℝ) : Pairs N ≃ₗᵢ[ℂ] Pairs N := (Dicke.go ω t).toLinearIsometryEquiv rfl

theorem turnover_apply (N : ℕ) (ω t : ℝ) (Ψ : Pairs N) : turnover N ω t Ψ = Dicke.go ω t Ψ := rfl

theorem fixed (N n : ℕ) (ω t : ℝ) : Dicke.go (N := N) ω t (together N n) = turn (ω * n * t) • together N n := by
  ext s
  rw [Dicke.go, spin_apply, PiLp.smul_apply, together_apply, smul_eq_mul]
  split_ifs with c
  · rw [c]
    congr 2
    ring
  · simp

theorem ticks {N : ℕ} (ω t : ℝ) (i : Fin N) (v : Pairs N) : low i (Dicke.go ω t v) = turn (ω * t) • Dicke.go ω t (low i v) := by
  ext s
  rw [PiLp.smul_apply, low_apply, Dicke.go, spin_apply, spin_apply, low_apply, smul_eq_mul]
  split_ifs with c
  · simp
  · rw [Finset.card_insert_of_notMem c, ← mul_assoc, ← turn_add]
    push_cast
    congr 2
    ring

/-- `2 n` atoms of which it is undecided whether `n` or `n + 1` are in the upper level. -/
noncomputable def undecided (n : ℕ) : Pairs (2 * n) := ∑ e : Fin 2, (((√2)⁻¹ : ℝ) : ℂ) • together (2 * n) (n + e)

theorem parts (n : ℕ) {ω : ℝ} (hω : ω ≠ 0) : Began.Parts (Dicke.go ω) (fun e : Fin 2 => ω * (n + e : ℕ)) (fun e : Fin 2 => (((√2)⁻¹ : ℝ) : ℂ) • together (2 * n) (n + e)) (undecided n) where
  sum := rfl
  fixed e t := by rw [map_smul, fixed, smul_comm]
  differ e f h := by
    have := mul_left_cancel₀ hω h
    exact Fin.ext (by have : n + (e : ℕ) = n + f := by exact_mod_cast this
                      omega)

/-- **A universe of atoms that changes.** There are `2 n` atoms, and `K` is at most `n / 2`. After half a turn of the hands the universe is in a state that has nothing in common with the first one. The hands turn evenly, and the pairs agree with more than `(K - 1) / (2 n)`. So all conditions of `Anyhow.always` hold. -/
theorem atoms {n : ℕ} (hn : 0 < n) {ω : ℝ} (hω : ω ≠ 0) {K : ℕ} (h : 4 * K ≤ 2 * n) :
    Clocks (turnover (2 * n) ω) low (fun t => turn (ω * t)) (undecided n) ∧ (K - 1 : ℝ) / Fintype.card (Fin (2 * n)) < accord low (undecided n) ∧ ⟪undecided n, turnover (2 * n) ω (Real.pi / ω) (undecided n)⟫_ℂ = 0 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have P := parts n hω
  have r : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt two_pos.le, one_div]
  have r' : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by rw [← Complex.ofReal_mul, ← sq, r]; push_cast; rfl
  have o : ∀ e : Fin 2, ‖together (2 * n) (n + e)‖ = 1 := fun e => together_one (by omega)
  have one : ‖undecided n‖ = 1 := by
    have := P.square
    simp only [norm_smul, o, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, r, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at this
    rw [show (2 • (1 / 2) : ℝ) = 1 by norm_num] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  refine ⟨⟨one, low_small, separate, fun t i v => ticks ω t i v⟩, ?_, ?_⟩
  · rw [P.accord fun t i v => ticks ω t i v]
    simp only [Began.accord_smul, r, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero]
    rw [agree (by omega) (by omega), agree (by omega) (by omega), Fintype.card_fin]
    have k : (4 * K : ℝ) ≤ 2 * n := by exact_mod_cast h
    have : (1 / 2 : ℝ) * (n * ((2 * n : ℕ) - n + 1) / ((2 * n : ℕ) : ℝ) ^ 2) + 1 / 2 * ((n + 1 : ℕ) * ((2 * n : ℕ) - (n + 1 : ℕ) + 1) / ((2 * n : ℕ) : ℝ) ^ 2) = (n + 1) / (4 * n) := by
      push_cast
      field_simp
      ring
    rw [this]
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have cross : ⟪together (2 * n) n, together (2 * n) (n + 1)⟫_ℂ = 0 :=
      Began.energies (go := Dicke.go (N := 2 * n) ω) (fixed _ _ ω) (fixed _ _ ω) fun h => by
        have := mul_left_cancel₀ hω h
        push_cast at this
        linarith
    have cross' : ⟪together (2 * n) (n + 1), together (2 * n) n⟫_ℂ = 0 := by rw [← inner_conj_symm, cross, map_zero]
    have own : ∀ m, m ≤ 2 * n → ⟪together (2 * n) m, together (2 * n) m⟫_ℂ = 1 := fun m hm => by rw [inner_self_eq_norm_sq_to_K, together_one hm]; simp
    have t : turn (ω * (n + 1 : ℕ) * (Real.pi / ω)) = -turn (ω * n * (Real.pi / ω)) := by
      rw [show ω * (n + 1 : ℕ) * (Real.pi / ω) = ω * n * (Real.pi / ω) + Real.pi by push_cast; field_simp, turn_add]
      rw [show turn Real.pi = -1 from Complex.exp_pi_mul_I]
      ring
    rw [turnover_apply, undecided]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero, map_add, map_smul, fixed, t]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, cross, cross', own n (by omega), own (n + 1) (by omega)]
    ring

/-- A history that turns faster and faster, seen as a state. -/
noncomputable def restless (n : ℕ) : World ℝ (Pairs (2 * n)) := as fun s : ℝ => turn (s ^ 2) • together (2 * n) n

theorem restless_held (n : ℕ) : Held fun s : ℝ => turn (s ^ 2) • together (2 * n) n := ⟨1, fun s => by rw [norm_smul, turn_norm, one_mul, together_one (by omega)]⟩

/-- **A universe that is never twice in the same state.** It satisfies all conditions of `Anyhow.always`. At any two different outside times its states have nothing in common. -/
theorem never_back {n : ℕ} (hn : 0 < n) {ω : ℝ} {K : ℕ} (h : 4 * K ≤ 2 * n) :
    Clocks (Anyhow.go (turnover (2 * n) ω)) (fun i => thing ℝ (low i)) (fun t => turn (ω * t)) (restless n) ∧
      (K - 1 : ℝ) / Fintype.card (Fin (2 * n)) < accord (fun i => thing ℝ (low i)) (restless n) ∧
      ∀ s r, s ≠ r → ⟪Anyhow.go (turnover (2 * n) ω) s (restless n), Anyhow.go (turnover (2 * n) ω) r (restless n)⟫_ℂ = 0 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have held := restless_held n
  refine ⟨⟨?_, fun i => (thing_norm _).trans_le (low_small i), fun i j hij => ?_, fun t i v => ?_⟩, ?_, fun s r hsr => ?_⟩
  · exact as_norm fun s => by rw [norm_smul, turn_norm, one_mul, together_one (by omega)]
  · have := congrArg (thing ℝ) (separate (N := 2 * n) i j hij)
    rwa [map_mul, map_mul, ← ContinuousLinearMap.star_eq_adjoint, map_star] at this
  · exact go_thing (χ := fun t => turn (ω * t)) (turn_split ω) (fun t v => ticks ω t i v) t v
  · have e : ∀ s : ℝ, ‖mean low (turn (s ^ 2) • together (2 * n) n)‖ = ‖mean low (together (2 * n) n)‖ := fun s => by rw [map_smul, norm_smul, turn_norm, one_mul]
    rw [← mean_sq, mean_thing, restless, thing_as _ held, as_norm e, mean_sq, agree (by omega) (by omega), Fintype.card_fin]
    have k : (4 * K : ℝ) ≤ 2 * n := by exact_mod_cast h
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have back : ∀ t, (turnover (2 * n) ω t).symm (together (2 * n) n) = turn (-(ω * n * t)) • together (2 * n) n := fun t => by
      rw [← (turnover (2 * n) ω t).injective.eq_iff, LinearIsometryEquiv.apply_symm_apply, map_smul, turnover_apply, fixed, smul_smul, ← turn_add, add_neg_cancel]
      simp [turn]
    have m : ∀ s, Anyhow.go (turnover (2 * n) ω) s (restless n) = as fun t => turn ((t - s) ^ 2 + ω * n * s) • together (2 * n) n := fun s => by
      rw [restless, go_as _ s held]
      refine congrArg as (funext fun t => ?_)
      rw [map_smul, map_smul, back, map_smul, turnover_apply, fixed, smul_smul, smul_smul, mul_assoc, ← turn_add, ← turn_add, add_comm]
      congr 2
      ring
    have hm : ∀ s, Held fun t : ℝ => turn ((t - s) ^ 2 + ω * n * s) • together (2 * n) n := fun s => ⟨1, fun t => by rw [norm_smul, turn_norm, one_mul, together_one (by omega)]⟩
    have d : r - s ≠ 0 := sub_ne_zero.mpr hsr.symm
    have own : ⟪together (2 * n) n, together (2 * n) n⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, together_one (by omega)]; simp
    rw [m, m, as_inner (hm s) (hm r)]
    refine overall_turning (s := Real.pi / (2 * (r - s))) (c := -1) ((hm s).inner (hm r)) (by norm_num) fun t => ?_
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, own, mul_one, mul_one, Began.turn_conj, Began.turn_conj, ← turn_add, ← turn_add, show (-1 : ℂ) = turn (-Real.pi) by simp [turn, Complex.exp_neg], ← turn_add]
    congr 1
    field_simp
    ring

#print axioms turnover_apply
#print axioms fixed
#print axioms ticks
#print axioms parts
#print axioms atoms
#print axioms restless_held
#print axioms never_back
end Changing
