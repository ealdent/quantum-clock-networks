import OneTime
import Mostly

/- **An example with a time, among many states without one.** The clocks have two levels each and do not act on each other. A basic state is the set of the clocks that are in the upper level. The total energy fixes how many there are, `n`. The state in which all sets of `n` clocks have the same amplitude has a time. -/
namespace Dicke
open scoped InnerProductSpace ComplexConjugate
open Accord Instants OneTime Mostly ContinuousLinearMap

variable {N : ℕ}

/-- The states of `N` clocks with two levels each. -/
abbrev Pairs (N : ℕ) := EuclideanSpace ℂ (Finset (Fin N))

/-- The hand of clock `i` takes the clock from the upper level to the lower one. -/
noncomputable def low (i : Fin N) : Pairs N →L[ℂ] Pairs N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Ψ => WithLp.toLp 2 fun s => if i ∈ s then 0 else Ψ (insert i s)
      map_add' := fun Ψ Φ => by ext s; by_cases h : i ∈ s <;> simp [h]
      map_smul' := fun c Ψ => by ext s; by_cases h : i ∈ s <;> simp [h] }

/-- The opposite step. -/
noncomputable def high (i : Fin N) : Pairs N →L[ℂ] Pairs N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Ψ => WithLp.toLp 2 fun s => if i ∈ s then Ψ (s.erase i) else 0
      map_add' := fun Ψ Φ => by ext s; by_cases h : i ∈ s <;> simp [h]
      map_smul' := fun c Ψ => by ext s; by_cases h : i ∈ s <;> simp [h] }

theorem low_apply (i : Fin N) (Ψ : Pairs N) (s : Finset (Fin N)) : low i Ψ s = if i ∈ s then 0 else Ψ (insert i s) := rfl

theorem high_apply (i : Fin N) (Ψ : Pairs N) (s : Finset (Fin N)) : high i Ψ s = if i ∈ s then Ψ (s.erase i) else 0 := rfl

/-- Sums over the sets without `i` and over the sets with `i`. -/
theorem flip_sum {E : Type*} [AddCommMonoid E] (i : Fin N) (f : Finset (Fin N) → E) : ∑ s, (if i ∈ s then 0 else f (insert i s)) = ∑ s, if i ∈ s then f s else 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.sum_filter]
  · refine Finset.sum_bij' (fun s _ => insert i s) (fun s _ => s.erase i) ?_ ?_ ?_ ?_ ?_
    · intro s _; simp
    · intro s _; simp
    · intro s hs; exact Finset.erase_insert (by simpa using hs)
    · intro s hs; exact Finset.insert_erase (by simpa using hs)
    · intro s _; rfl

theorem adjoint_low (i : Fin N) : adjoint (low i) = high i := by
  symm
  rw [eq_adjoint_iff]
  intro Ψ Φ
  simp only [PiLp.inner_apply, low_apply, high_apply]
  have := flip_sum i fun s => ⟪Ψ (s.erase i), Φ s⟫_ℂ
  calc _ = ∑ s, (if i ∈ s then ⟪Ψ (s.erase i), Φ s⟫_ℂ else 0) := Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
    _ = _ := this.symm
    _ = _ := Finset.sum_congr rfl fun s _ => by
      split_ifs with h
      · simp
      · rw [Finset.erase_insert h]

theorem low_small (i : Fin N) : ‖low i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Ψ => ?_
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [low_apply]
  calc _ = ∑ s, (if i ∈ s then 0 else ‖Ψ (insert i s)‖ ^ 2) := Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
    _ = ∑ s, (if i ∈ s then ‖Ψ s‖ ^ 2 else 0) := flip_sum i fun s => ‖Ψ s‖ ^ 2
    _ ≤ _ := Finset.sum_le_sum fun s _ => by
      split_ifs
      · exact le_rfl
      · positivity

theorem separate : Separate (low (N := N)) := fun i j hij => by
  rw [adjoint_low]
  ext Ψ s
  simp only [ContinuousLinearMap.mul_apply, low_apply, high_apply, Finset.mem_insert, Finset.mem_erase]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi, hj, hij, hij.symm]
  rw [Finset.erase_insert_of_ne hij]

/-- A movement that gives every basic state its own phase. -/
noncomputable def spin (f : Finset (Fin N) → ℝ) : Pairs N →ₗᵢ[ℂ] Pairs N where
  toFun Ψ := WithLp.toLp 2 fun s => turn (f s) * Ψ s
  map_add' Ψ Φ := by ext s; simp [mul_add]
  map_smul' c Ψ := by ext s; simp; ring
  norm_map' Ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by
      show ‖turn (f s) * Ψ s‖ ^ 2 = _
      rw [norm_mul, turn_norm, one_mul]

theorem spin_apply (f : Finset (Fin N) → ℝ) (Ψ : Pairs N) (s : Finset (Fin N)) : spin f Ψ s = turn (f s) * Ψ s := rfl

/-- The movement by the total energy, which is `ω` for each clock in the upper level. -/
noncomputable def go (ω t : ℝ) : Pairs N →ₗᵢ[ℂ] Pairs N := spin fun s => ω * t * s.card

/-- All sets of `n` clocks with the same amplitude. -/
noncomputable def together (N n : ℕ) : Pairs N := WithLp.toLp 2 fun s => if s.card = n then (((√(N.choose n))⁻¹ : ℝ) : ℂ) else 0

theorem together_apply (n : ℕ) (s : Finset (Fin N)) : together N n s = if s.card = n then (((√(N.choose n))⁻¹ : ℝ) : ℂ) else 0 := rfl

theorem count (n : ℕ) (x : ℝ) : ∑ s : Finset (Fin N), (if s.card = n then x else 0) = N.choose n * x := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have := Finset.card_powersetCard n (Finset.univ : Finset (Fin N))
  rw [Finset.card_univ, Fintype.card_fin] at this
  rw [← this]
  congr 1
  ext s
  simp [Finset.mem_powersetCard]

theorem together_one {n : ℕ} (h : n ≤ N) : ‖together N n‖ = 1 := by
  have p : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos h
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  calc _ = ∑ s : Finset (Fin N), (if s.card = n then ((N.choose n : ℝ))⁻¹ else 0) := Finset.sum_congr rfl fun s _ => by
        rw [together_apply]
        split_ifs
        · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt p.le]
        · simp
    _ = 1 := by rw [count, mul_inv_cancel₀ p.ne']

/-- This state does not change, and the clocks run in it. -/
theorem timeless {n : ℕ} (h : n ≤ N) {ω : ℝ} (hω : ω ≠ 0) : Timeless (go (N := N) ω) low ω (together N n) where
  one := together_one h
  rest t := ⟨turn (ω * t * n), by
    ext s
    rw [go, spin_apply, PiLp.smul_apply, together_apply, smul_eq_mul]
    split_ifs with c
    · rw [c]
    · simp⟩
  small := low_small
  separate := separate
  ticks t i v := by
    ext s
    rw [PiLp.smul_apply, low_apply, go, spin_apply, spin_apply, low_apply, smul_eq_mul]
    split_ifs with c
    · simp
    · rw [Finset.card_insert_of_notMem c, ← mul_assoc, ← turn_add]
      push_cast
      congr 2
      ring
  runs := hω

/-- **The pairs agree in this state.** With half of the clocks in the upper level, the agreement is more than one quarter. -/
theorem agree {n : ℕ} (h : n ≤ N) (hN : 0 < N) : accord low (together N n) = n * (N - n + 1) / (N : ℝ) ^ 2 := by
  have p : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos h
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : ∀ s : Finset (Fin N), (∑ i, low i (together N n)) s = if s.card + 1 = n then (((N - s.card : ℕ) : ℝ) * (√(N.choose n))⁻¹ : ℝ) else 0 := fun s => by
    have : (∑ i, low i (together N n)) s = ∑ i, low i (together N n) s := by
      exact map_sum (EuclideanSpace.proj s : Pairs N →L[ℂ] ℂ) (fun i => low i (together N n)) Finset.univ
    rw [this]
    simp only [low_apply, together_apply]
    have c : ∀ i, (if i ∈ s then (0 : ℂ) else if (insert i s).card = n then (((√(N.choose n))⁻¹ : ℝ) : ℂ) else 0) = if i ∈ s then 0 else if s.card + 1 = n then (((√(N.choose n))⁻¹ : ℝ) : ℂ) else 0 := fun i => by
      split_ifs with a b c c <;> first | rfl | (rw [Finset.card_insert_of_notMem a] at b; exact absurd b c) | (rw [Finset.card_insert_of_notMem a] at b; exact absurd c b)
    rw [Finset.sum_congr rfl fun i _ => c i, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have k : (Finset.univ.filter fun i => i ∉ s).card = N - s.card := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      simp
    rw [k]
    split_ifs
    · push_cast; rfl
    · simp
  have sq : ‖∑ i, low i (together N n)‖ ^ 2 = n * (N - n + 1) := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
    rcases Nat.eq_zero_or_pos n with z | z
    · rw [Finset.sum_eq_zero fun s _ => by rw [e, if_neg (by omega)]; simp]
      simp [z]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero z.ne'
    have q : (N.choose (m + 1) : ℝ) * (m + 1) = N.choose m * (N - m) := by
      have := Nat.choose_succ_right_eq N m
      have c := congrArg (Nat.cast (R := ℝ)) this
      push_cast [Nat.cast_sub (show m ≤ N by omega)] at c
      exact c
    calc _ = ∑ s : Finset (Fin N), (if s.card = m then ((N - m : ℝ) ^ 2 * (N.choose (m + 1) : ℝ)⁻¹) else 0) := Finset.sum_congr rfl fun s _ => by
          rw [e]
          by_cases c : s.card = m
          · rw [if_pos (by omega), if_pos c, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt p.le, c, Nat.cast_sub (by omega)]
          · rw [if_neg (by omega), if_neg c]; simp
      _ = N.choose m * ((N - m : ℝ) ^ 2 * (N.choose (m + 1) : ℝ)⁻¹) := count m _
      _ = _ := by
          have p' : (N.choose (m + 1) : ℝ) ≠ 0 := p.ne'
          push_cast
          field_simp
          linear_combination (-(N - m : ℝ)) * q
  rw [← mean_sq, mean_apply, norm_smul, mul_pow, sq, norm_inv, Complex.norm_natCast, Fintype.card_fin]
  field_simp

/-- **A time in the example.** With half of the clocks in the upper level, the state without change has `K` moments as soon as there are at least `4 K` clocks. -/
theorem half {n : ℕ} (hn : 0 < n) {ω : ℝ} (hω : ω ≠ 0) {K : ℕ} (hK : K ≠ 0) (h : 4 * K ≤ 2 * n) :
    Orthonormal ℂ (fun k : Fin K => moment low (together (2 * n) n) K (2 * Real.pi * (k : ℕ) / K)) ∧
      together (2 * n) n = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment low (together (2 * n) n) K (2 * Real.pi * (k : ℕ) / K) := by
  have t := timeless (N := 2 * n) (n := n) (by omega) hω
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have k : (4 * K : ℝ) ≤ 2 * n := by exact_mod_cast h
  have := t.emerges hK (by
    rw [agree (by omega) (by omega), Fintype.card_fin]
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith)
  exact ⟨this.1, this.2.1⟩

/-- The states with `n` clocks in the upper level. -/
def level (N n : ℕ) : Submodule ℂ (Pairs N) where
  carrier := {Ψ | ∀ s, s.card ≠ n → Ψ s = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {Ψ Φ} h k s hs => by show Ψ s + Φ s = 0; rw [h s hs, k s hs, add_zero]
  smul_mem' := fun c Ψ h s hs => by show c * Ψ s = 0; rw [h s hs, mul_zero]

theorem together_mem (n : ℕ) : together N n ∈ level N n := fun s hs => by rw [together_apply, if_neg hs]

/-- **Almost all other states with the same energy have no time.** -/
theorem rare {κ : Type*} [Fintype κ] {n : ℕ} (b : OrthonormalBasis κ ℂ (level N n)) (ε : ℝ) [DecidablePred fun k => ε ≤ accord low (b k : Pairs N)] :
    (Finset.univ.filter fun k => ε ≤ accord low (b k : Pairs N)).card * ε ≤ Fintype.card κ / N := by
  have := mostly low_small (S := level N n) (a := low) (fun i => ⟨spin fun s => if i ∈ s then Real.pi else 0, turn Real.pi, ?_, ?_, ?_, ?_⟩) b ε
  · rwa [Fintype.card_fin] at this
  · rw [turn, Complex.exp_pi_mul_I]; norm_num
  · intro v hv s hs
    rw [spin_apply, hv s hs, mul_zero]
  · intro v
    ext s
    rw [PiLp.smul_apply, low_apply, spin_apply, spin_apply, low_apply, smul_eq_mul]
    by_cases c : i ∈ s <;> simp [c, turn]
  · intro j hj v
    ext s
    rw [low_apply, spin_apply, spin_apply, low_apply]
    by_cases c : j ∈ s <;> by_cases d : i ∈ s <;> simp [c, d, hj.symm]

#print axioms low_apply
#print axioms high_apply
#print axioms flip_sum
#print axioms adjoint_low
#print axioms low_small
#print axioms separate
#print axioms spin_apply
#print axioms together_apply
#print axioms count
#print axioms together_one
#print axioms timeless
#print axioms agree
#print axioms half
#print axioms together_mem
#print axioms rare
end Dicke

#print axioms Dicke.adjoint_low
#print axioms Dicke.low_small
#print axioms Dicke.separate
#print axioms Dicke.timeless
#print axioms Dicke.agree
#print axioms Dicke.half
#print axioms Dicke.rare
