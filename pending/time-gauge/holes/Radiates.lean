import Shell
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/- **What time a black hole with its radiation contains.** The hole and the radiation have one total energy `M`. If the radiation has the energy `x`, the hole has `M - x`, and it has a certain number of states with this energy. Take all states of the pair in which every pair of states with the right energy has the same chance. They differ only in the signs of the amplitudes. This page shows that almost all of them bring the same time along: minus the logarithm of the weight is the entropy that the hole has lost. For a black hole this is the outside time multiplied by the temperature. The error is computed. -/
namespace Radiates
open scoped ComplexConjugate Matrix
open Nearly Ownclock Shell

/-- The average over all choices of signs. -/
noncomputable def mean {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℤˣ) → ℝ) : ℝ := (∑ s, f s) / Fintype.card (ι → ℤˣ)

/-- All but a share `δ` of the choices of signs have the property `P`. -/
def Most {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ℝ) (P : (ι → ℤˣ) → Prop) : Prop := ∃ B : Finset (ι → ℤˣ), (B.card : ℝ) ≤ δ * Fintype.card (ι → ℤˣ) ∧ ∀ s, s ∉ B → P s

/-- If the share is less than one, there is at least one such choice. -/
theorem Most.some {ι : Type*} [Fintype ι] [DecidableEq ι] {δ : ℝ} {P : (ι → ℤˣ) → Prop} (h : Most δ P) (hδ : δ < 1) : ∃ s, P s := by
  obtain ⟨B, hB, good⟩ := h
  by_contra c
  push_neg at c
  have all : B = Finset.univ := Finset.eq_univ_iff_forall.mpr fun s => by_contra fun n => c s (good s n)
  have n : (0 : ℝ) < Fintype.card (ι → ℤˣ) := by exact_mod_cast Fintype.card_pos
  rw [all, Finset.card_univ] at hB
  nlinarith

/-- If one sign turns `f` around, the sum over all signs is zero. -/
theorem cancel {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) {f : (ι → ℤˣ) → ℝ} (odd : ∀ s, f (s * Pi.mulSingle x (-1)) = -f s) : ∑ s, f s = 0 := by
  have h := Equiv.sum_comp (Equiv.mulRight (Pi.mulSingle x (-1) : ι → ℤˣ)) f
  simp only [Equiv.coe_mulRight, odd, Finset.sum_neg_distrib] at h
  linarith

/-- **Most choices are not far above the average.** -/
theorem markov {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℤˣ) → ℝ} (pos : ∀ s, 0 ≤ f s) {B δ : ℝ} (hδ : 0 < δ) (avg : mean f ≤ B) : Most δ fun s => f s ≤ B / δ := by
  refine ⟨Finset.univ.filter fun s => B / δ < f s, ?_, fun s hs => by simpa using hs⟩
  have n : (0 : ℝ) < Fintype.card (ι → ℤˣ) := by exact_mod_cast Fintype.card_pos
  have a : ∑ s, f s ≤ B * Fintype.card (ι → ℤˣ) := (div_le_iff₀ n).mp avg
  have b0 : 0 ≤ B := le_trans (div_nonneg (Finset.sum_nonneg fun s _ => pos s) n.le) avg
  rcases b0.eq_or_lt with z | z
  · have s0 : ∑ s, f s = 0 := le_antisymm (by rw [← z, zero_mul] at a; exact a) (Finset.sum_nonneg fun s _ => pos s)
    have f0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => pos s).mp s0
    rw [Finset.filter_eq_empty_iff.mpr fun s hs => by rw [f0 s hs, ← z, zero_div]; exact lt_irrefl _, Finset.card_empty, Nat.cast_zero]
    positivity
  · have c : ((Finset.univ.filter fun s => B / δ < f s).card : ℝ) * (B / δ) ≤ ∑ s, f s := by
      calc _ = ∑ _s ∈ Finset.univ.filter fun s => B / δ < f s, B / δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ Finset.univ.filter fun s => B / δ < f s, f s := Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2.le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => pos s
    have d := c.trans a
    rw [mul_div_assoc', div_le_iff₀ hδ] at d
    nlinarith

variable {ρ η : Type*} [Fintype ρ] [Fintype η] [DecidableEq ρ] [DecidableEq η]

/-- The state with the real amplitudes `A` and the signs `s`. -/
noncomputable def signed (A : ρ → η → ℝ) (s : ρ × η → ℤˣ) : Matrix ρ η ℂ := fun r h => (((s (r, h) : ℤ) : ℝ) * A r h : ℝ)

theorem unit_sq (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> rw [h] <;> norm_num

omit [Fintype ρ] [DecidableEq ρ] [DecidableEq η] in
/-- What the first part looks like alone. -/
theorem reduced (A : ρ → η → ℝ) (s : ρ × η → ℤˣ) (r q : ρ) : (signed A s * (signed A s)ᴴ) r q = ((∑ h, (((s (r, h) : ℤ) : ℝ) * A r h) * (((s (q, h) : ℤ) : ℝ) * A q h) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.conjTranspose_apply, signed, signed, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]

/-- For two different states of the first part, the square of what connects them is small on average. -/
theorem pairs (A : ρ → η → ℝ) {r q : ρ} (ne : r ≠ q) : ∑ s : ρ × η → ℤˣ, ‖(signed A s * (signed A s)ᴴ) r q‖ ^ 2 = Fintype.card (ρ × η → ℤˣ) * ∑ h, (A r h * A q h) ^ 2 := by
  have e : ∀ s : ρ × η → ℤˣ, ‖(signed A s * (signed A s)ᴴ) r q‖ ^ 2 = ∑ h, ∑ k, (((s (r, h) : ℤ) : ℝ) * ((s (q, h) : ℤ) : ℝ) * ((s (r, k) : ℤ) : ℝ) * ((s (q, k) : ℤ) : ℝ)) * (A r h * A q h * (A r k * A q k)) := fun s => by
    rw [reduced, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single h]
  · rw [Finset.sum_congr rfl fun s _ => show _ = (A r h * A q h) ^ 2 by linear_combination (A r h * A q h) ^ 2 * (((s (q, h) : ℤ) : ℝ) * ((s (q, h) : ℤ) : ℝ) * unit_sq (s (r, h)) + unit_sq (s (q, h)))]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro k _ hk
    refine cancel (r, h) fun s => ?_
    set f : ρ × η → ℤˣ := Pi.mulSingle (r, h) (-1) with hf
    have a : (s * f) (r, h) = -s (r, h) := by rw [Pi.mul_apply, hf, Pi.mulSingle_eq_same, mul_neg, mul_one]
    have b : ∀ y, y ≠ (r, h) → (s * f) y = s y := fun y hy => by rw [Pi.mul_apply, hf, Pi.mulSingle_eq_of_ne hy, mul_one]
    rw [a, b (q, h) fun g => ne (congrArg Prod.fst g).symm, b (r, k) fun g => hk (congrArg Prod.snd g), b (q, k) fun g => ne (congrArg Prod.fst g).symm]
    push_cast
    ring
  · exact fun g => absurd (Finset.mem_univ h) g

/-- **How far a state with random signs is from its plain weights, on average.** This is an exact formula, for any amplitudes. -/
theorem spread (A : ρ → η → ℝ) (r : ρ) : mean (fun s => off (signed A s) (fun r => ∑ h, A r h ^ 2) r) = (∑ q ∈ Finset.univ.erase r, ∑ h, (A r h * A q h) ^ 2) / ∑ h, A r h ^ 2 := by
  have n : (Fintype.card (ρ × η → ℤˣ) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have d : ∀ s, (signed A s * (signed A s)ᴴ - Matrix.diagonal fun r => ((∑ h, A r h ^ 2 : ℝ) : ℂ)) r r = 0 := fun s => by
    rw [Matrix.sub_apply, reduced, Matrix.diagonal_apply_eq, sub_eq_zero]
    congr 1
    exact Finset.sum_congr rfl fun h _ => by linear_combination A r h ^ 2 * unit_sq (s (r, h))
  have o : ∀ s, ∑ q, ‖(signed A s * (signed A s)ᴴ - Matrix.diagonal fun r => ((∑ h, A r h ^ 2 : ℝ) : ℂ)) r q‖ ^ 2 = ∑ q ∈ Finset.univ.erase r, ‖(signed A s * (signed A s)ᴴ) r q‖ ^ 2 := fun s => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), d, norm_zero, zero_pow two_ne_zero, zero_add]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ (Finset.ne_of_mem_erase hq).symm, sub_zero]
  simp only [mean, off, o]
  rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl fun q hq => pairs A (Finset.ne_of_mem_erase hq).symm, ← Finset.mul_sum]
  field_simp

variable (e : ρ → ℝ) (ε : η → ℝ) (M : ℝ)

/-- The number of states of the hole that fit to the state `r` of the radiation. -/
noncomputable def holes (r : ρ) : ℕ := (Finset.univ.filter fun h => e r + ε h = M).card

/-- The number of states of the radiation with the same energy as `r`. -/
noncomputable def rays (r : ρ) : ℕ := (Finset.univ.filter fun q => e q = e r).card

/-- The amplitudes. All pairs with the total energy `M` occur, and `a x` is the amplitude if the radiation has the energy `x`. -/
noncomputable def even (a : ℝ → ℝ) (r : ρ) (h : η) : ℝ := if e r + ε h = M then a (e r) else 0

omit [Fintype ρ] [DecidableEq ρ] [DecidableEq η] in
theorem even_sum (a : ℝ → ℝ) (r : ρ) : ∑ h, even e ε M a r h ^ 2 = a (e r) ^ 2 * holes e ε M r := by
  simp only [even, ite_pow, zero_pow two_ne_zero]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, holes, mul_comm]

omit [Fintype ρ] [Fintype η] [DecidableEq ρ] [DecidableEq η] in
theorem fixed (a : ℝ → ℝ) (s : ρ × η → ℤˣ) : Fixed e ε M (signed (even e ε M a) s) := fun r h n => by
  by_contra c
  exact n (by rw [signed, even, if_neg c, mul_zero, Complex.ofReal_zero])

/-- **The hole must be the larger part.** The average distance at the state `r` of the radiation is at most `a² * rays`. -/
theorem average (a : ℝ → ℝ) (r : ρ) : mean (fun s => off (signed (even e ε M a) s) (fun r => a (e r) ^ 2 * holes e ε M r) r) ≤ a (e r) ^ 2 * rays e r := by
  have h := spread (even e ε M a) r
  simp only [even_sum] at h
  rw [h]
  have b : ∑ q ∈ Finset.univ.erase r, ∑ h, (even e ε M a r h * even e ε M a q h) ^ 2 ≤ a (e r) ^ 2 * rays e r * (a (e r) ^ 2 * holes e ε M r) := by
    calc _ ≤ ∑ q, ∑ h, (even e ε M a r h * even e ε M a q h) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ ≤ ∑ q, if e q = e r then a (e r) ^ 2 * (a (e r) ^ 2 * holes e ε M r) else 0 := Finset.sum_le_sum fun q _ => by
          split_ifs with g
          · rw [← even_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun h _ => ?_
            rw [mul_pow, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [even, g]
            split_ifs
            · exact le_rfl
            · rw [zero_pow two_ne_zero]; exact sq_nonneg _
          · refine le_of_eq (Finset.sum_eq_zero fun h _ => ?_)
            rw [even, even]
            split_ifs with x y
            · exact absurd (by linarith) g
            all_goals simp
      _ = _ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, rays]
          ring
  rcases (by positivity : 0 ≤ a (e r) ^ 2 * holes e ε M r).eq_or_lt with z | z
  · rw [← z, div_zero]
    positivity
  · exact (div_le_iff₀ z).mpr b

/-- Averages of sums. -/
theorem mean_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] (S : Finset κ) {f : κ → (ι → ℤˣ) → ℝ} {B : κ → ℝ} (h : ∀ r, mean (f r) ≤ B r) : mean (fun s => ∑ r ∈ S, f r s) ≤ ∑ r ∈ S, B r := by
  rw [mean, Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_le_sum fun r _ => h r

/-- **Almost every state brings the same time along.** For all but a share `δ` of the choices of signs, the own movement of the radiation differs from the movement by the weights `a² * holes` by at most `|t|` times the root of `(∑ a² * rays) / δ`, at every time `t`. -/
theorem typical (a : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Most δ fun s : ρ × η → ℤˣ => ∀ V p, Weighs (signed (even e ε M a) s * (signed (even e ε M a) s)ᴴ) V p → ∀ t,
      size (own V p t * signed (even e ε M a) s - given (fun r => a (e r) ^ 2 * holes e ε M r) t * signed (even e ε M a) s) ≤ |t| * √((∑ r, a (e r) ^ 2 * rays e r) / δ) := by
  have pos : ∀ r, 0 ≤ a (e r) ^ 2 * (holes e ε M r : ℝ) := fun r => by positivity
  obtain ⟨B, hB, good⟩ := markov (fun s => Finset.sum_nonneg fun r _ => off_nonneg (signed (even e ε M a) s) pos r) hδ (mean_sum Finset.univ (average e ε M a))
  refine ⟨B, hB, fun s hs V p w t => ?_⟩
  have n := nearly w pos (fun r z h => ?_) t
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_abs, Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun r _ => by positivity) hδ.le)]
    exact n.trans (mul_le_mul_of_nonneg_left (good s hs) (sq_nonneg _))
  · rw [← even_sum] at z
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp z h (Finset.mem_univ h)
    rw [signed, pow_eq_zero_iff two_ne_zero |>.mp this, mul_zero, Complex.ofReal_zero]

omit [Fintype ρ] [Fintype η] [DecidableEq η] in
/-- A movement by weights, compared with a movement by energies. Let minus the logarithm of the weight be `β` times the energy, up to a constant and up to the error `g r`. Then the movement by the weights for the time `t` is the movement by the energies for the time `β * t`, up to a phase. The error is `|t|` times the root of the mean square of `g`. -/
theorem compare [Fintype ρ] [Fintype η] {C : Matrix ρ η ℂ} {σ g : ρ → ℝ} {β m : ℝ} (is : ∀ r h, C r h ≠ 0 → |Real.log (σ r) - (m - β * e r)| ≤ g r) (t : ℝ) :
    size (given σ t * C - Complex.exp ((t * m : ℝ) * Complex.I) • (out e (β * t) * C)) ≤ |t| * √(∑ r, chance C r * g r ^ 2) := by
  have pos : 0 ≤ ∑ r, chance C r * g r ^ 2 := Finset.sum_nonneg fun r _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_abs, Real.sq_sqrt pos, size_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [chance, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases z : C r h = 0
  · rw [Matrix.sub_apply, Matrix.smul_apply, given, out, Matrix.diagonal_mul, Matrix.diagonal_mul, z]; simp
  have x : (given σ t * C - Complex.exp ((t * m : ℝ) * Complex.I) • (out e (β * t) * C)) r h = (phase (σ r) t - phase (Real.exp (m - β * e r)) t) * C r h := by
    rw [Matrix.sub_apply, Matrix.smul_apply, given, out, Matrix.diagonal_mul, Matrix.diagonal_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, ← sub_mul, phase, phase, Real.log_exp]
    congr 3
    push_cast
    ring
  rw [x, norm_mul, mul_pow]
  have b : ‖phase (σ r) t - phase (Real.exp (m - β * e r)) t‖ ^ 2 ≤ t ^ 2 * g r ^ 2 := by
    refine (apart _ _ _).trans ?_
    rw [Real.log_exp, ← sq_abs (_ - _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (is r h z) 2) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans_eq (by ring)

/-- All pairs with the total energy `M` have the same chance. -/
noncomputable def level (e : ρ → ℝ) (ε : η → ℝ) (M : ℝ) : ℝ → ℝ := fun _ => (√(∑ r, (holes e ε M r : ℝ)))⁻¹

/-- The state in which all pairs with the total energy `M` have the same chance, with the signs `s`. -/
noncomputable abbrev equal (s : ρ × η → ℤˣ) : Matrix ρ η ℂ := signed (even e ε M (level e ε M)) s

omit [DecidableEq ρ] [DecidableEq η] in
theorem level_sq (r : ρ) : level e ε M (e r) ^ 2 = (∑ r, (holes e ε M r : ℝ))⁻¹ := by
  rw [level, inv_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]

omit [Fintype ρ] [DecidableEq ρ] [DecidableEq η] in
/-- The chance of the state `r` of the radiation. It does not depend on the signs. -/
theorem chances (a : ℝ → ℝ) (s : ρ × η → ℤˣ) (r : ρ) : chance (signed (even e ε M a) s) r = a (e r) ^ 2 * holes e ε M r := by
  rw [chance, ← even_sum]
  exact Finset.sum_congr rfl fun h _ => by rw [signed, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, pow_two ((s (r, h) : ℤ) : ℝ), unit_sq, one_mul]

omit [Fintype ρ] [DecidableEq ρ] [DecidableEq η] in
theorem occurs {a : ℝ → ℝ} {s : ρ × η → ℤˣ} {r : ρ} {h : η} (z : signed (even e ε M a) s r h ≠ 0) : holes e ε M r ≠ 0 :=
  Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ h, fixed e ε M a s r h z⟩)

/-- The mean square of `g` over all pairs with the total energy `M`. -/
noncomputable def square (g : ρ → ℝ) : ℝ := (∑ r, (holes e ε M r : ℝ) * g r ^ 2) / ∑ r, (holes e ε M r : ℝ)

omit [DecidableEq ρ] [DecidableEq η] in
theorem square_eq (g : ρ → ℝ) (s : ρ × η → ℤˣ) : ∑ r, chance (equal e ε M s) r * g r ^ 2 = square e ε M g := by
  rw [square, Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ => by rw [chances, level_sq]; ring

/-- **The own time of the radiation is the outside time multiplied by a temperature.** Let the entropy of the hole, the logarithm of the number of its states, fall by `β` times the energy of the radiation, up to the error `g r`. Take the states of hole and radiation in which every pair with the total energy `M` has the same chance, with all choices of signs. For all but a share `δ` of the choices the own movement of the radiation for the time `t` is the movement by the outside time `β * t`. The error is at most `|t|` times the sum of two numbers. The first one is the root of (number of states of the radiation) / (`δ` * number of states of the hole), counted as the sums of `rays` and `holes`. The second one is the root of the mean square of `g`. -/
theorem time {β m δ : ℝ} {g : ρ → ℝ} (hδ : 0 < δ) (some_ : 0 < ∑ r, (holes e ε M r : ℝ)) (is : ∀ r, holes e ε M r ≠ 0 → |Real.log (holes e ε M r) - (m - β * e r)| ≤ g r) :
    Most δ fun s : ρ × η → ℤˣ => ∀ V p, Weighs (equal e ε M s * (equal e ε M s)ᴴ) V p → ∀ t, ∃ c : ℂ, ‖c‖ = 1 ∧
      size (own V p t * equal e ε M s - c • (out e (β * t) * equal e ε M s)) ≤ |t| * (√((∑ r, (rays e r : ℝ)) / (δ * ∑ r, (holes e ε M r : ℝ))) + √(square e ε M g)) := by
  obtain ⟨B, hB, good⟩ := typical e ε M (level e ε M) hδ
  refine ⟨B, hB, fun s hs V p w t => ?_⟩
  refine ⟨Complex.exp ((t * (m - Real.log (∑ r, (holes e ε M r : ℝ))) : ℝ) * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
  have a := good s hs V p w t
  have b := compare (e := e) (C := equal e ε M s) (σ := fun r => level e ε M (e r) ^ 2 * holes e ε M r) (g := g) (β := β) (m := m - Real.log (∑ r, (holes e ε M r : ℝ))) (fun r h z => by
    have n := occurs e ε M z
    beta_reduce
    rw [level_sq, Real.log_mul (inv_ne_zero some_.ne') (Nat.cast_ne_zero.mpr n), Real.log_inv]
    have := is r n
    rwa [show -Real.log (∑ r, (holes e ε M r : ℝ)) + Real.log (holes e ε M r) - (m - Real.log (∑ r, (holes e ε M r : ℝ)) - β * e r) = Real.log (holes e ε M r) - (m - β * e r) by ring]) t
  rw [square_eq] at b
  have q : (∑ r, level e ε M (e r) ^ 2 * (rays e r : ℝ)) / δ = (∑ r, (rays e r : ℝ)) / (δ * ∑ r, (holes e ε M r : ℝ)) := by
    simp only [level_sq]
    rw [← Finset.mul_sum]
    field_simp
  rw [q] at a
  refine (size_le _ (given (fun r => level e ε M (e r) ^ 2 * holes e ε M r) t * equal e ε M s) _).trans ?_
  rw [mul_add]
  exact add_le_add a b

/-- **A black hole with one side.** Units with `ħ = c = k = 1`. A black hole with the energy `E` has the entropy `4πGE²`, up to a constant `m` and an error `g`. Take the states of hole and radiation in which every pair with the total energy `M` has the same chance. For all but a share `δ` of the choices of signs, the own time is the outside time multiplied by the temperature `1 / (8πGM)` of Hawking. The error has two parts. The first one is small as long as the hole has more states than the radiation. The second one is the root of the mean square of `g + 4πGx²`, where `x` is the energy of the radiation. Against the main term `8πGMx` it is `x / (2M)`. -/
theorem hole {G m g δ : ℝ} (hG : 0 ≤ G) (hδ : 0 < δ) (some_ : 0 < ∑ r, (holes e ε M r : ℝ))
    (entropy : ∀ r, holes e ε M r ≠ 0 → |Real.log (holes e ε M r) - (m + 4 * Real.pi * G * (M - e r) ^ 2)| ≤ g) :
    Most δ fun s : ρ × η → ℤˣ => ∀ V p, Weighs (equal e ε M s * (equal e ε M s)ᴴ) V p → ∀ t, ∃ c : ℂ, ‖c‖ = 1 ∧
      size (own V p t * equal e ε M s - c • (out e (8 * Real.pi * G * M * t) * equal e ε M s)) ≤
        |t| * (√((∑ r, (rays e r : ℝ)) / (δ * ∑ r, (holes e ε M r : ℝ))) + √(square e ε M fun r => g + 4 * Real.pi * G * e r ^ 2)) := by
  refine time e ε M (m := m + 4 * Real.pi * G * M ^ 2) hδ some_ fun r n => ?_
  have h := abs_le.mp (entropy r n)
  have y : 0 ≤ 4 * Real.pi * G * e r ^ 2 := by have := Real.pi_pos.le; positivity
  rw [abs_le]
  constructor <;> nlinarith

omit [Fintype ρ] [DecidableEq ρ] in
/-- **The exact rate.** Let `S` be the entropy of the hole and `b` its slope, which is one divided by the temperature. Compare two parts of the radiation, with the energies `x < y`. Their relative phase under the own movement is exactly the one of the outside time multiplied by the temperature of the hole at an energy between `M - y` and `M - x`. No error is left. So the own time runs at the temperature that the hole has at that stage. -/
theorem stage {S b : ℝ → ℝ} {x y : ℝ} (lt : x < y) (slope : ∀ z ∈ Set.Icc (M - y) (M - x), HasDerivAt S (b z) z) (t : ℝ) :
    ∃ z ∈ Set.Ioo (M - y) (M - x), phase (Real.exp (S (M - x))) t * conj (phase (Real.exp (S (M - y))) t) = Complex.exp ((b z * t * (y - x) : ℝ) * Complex.I) := by
  obtain ⟨z, hz, h⟩ := exists_hasDerivAt_eq_slope S b (show M - y < M - x by linarith) (fun z hz => (slope z hz).continuousAt.continuousWithinAt) fun z hz => slope z (Set.Ioo_subset_Icc_self hz)
  refine ⟨z, hz, ?_⟩
  have h' : S (M - x) - S (M - y) = b z * (y - x) := by
    rw [h, show M - x - (M - y) = y - x by ring, div_mul_cancel₀ _ (sub_pos.mpr lt).ne']
  rw [phase, phase, Real.log_exp, Real.log_exp, ← Complex.exp_conj, ← Complex.exp_add, show b z * t * (y - x) = t * (S (M - x) - S (M - y)) by rw [h']; ring]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

omit [Fintype η] [DecidableEq η] in
/-- **Only heat gives exactly the outside time.** The movement by the weights `σ` is at all times the movement by the outside time multiplied by one temperature exactly if minus the logarithm of the weight is `β` times the energy, up to one constant. -/
theorem heat {C : Matrix ρ η ℂ} {σ : ρ → ℝ} {β : ℝ} : (∀ t, ∃ c : ℂ, given σ t * C = c • (out e (β * t) * C)) ↔ ∀ r q h k, C r h ≠ 0 → C q k ≠ 0 → Real.log (σ r) + β * e r = Real.log (σ q) + β * e q := by
  have s := still (e := fun r => -(Real.log (σ r) + β * e r)) (C := C)
  have turn : ∀ (t : ℝ) (c : ℂ), given σ t * C = c • (out e (β * t) * C) ↔ out (fun r => -(Real.log (σ r) + β * e r)) t * C = c • C := fun t c => by
    rw [← Matrix.ext_iff, ← Matrix.ext_iff]
    refine forall_congr' fun r => forall_congr' fun h => ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, given, out, out, Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.diagonal_mul, smul_eq_mul, smul_eq_mul]
    have a : phase (σ r) t = Complex.exp ((-(t * -(Real.log (σ r) + β * e r)) : ℝ) * Complex.I) * Complex.exp ((-(β * t * e r) : ℝ) * Complex.I) := by
      rw [phase, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [a]
    constructor
    · intro g
      refine mul_left_cancel₀ (Complex.exp_ne_zero ((-(β * t * e r) : ℝ) * Complex.I)) ?_
      linear_combination g
    · intro g
      linear_combination Complex.exp ((-(β * t * e r) : ℝ) * Complex.I) * g
  simp only [turn]
  rw [s]
  simp only [neg_inj]

omit [Fintype η] [DecidableEq η] in
/-- **A black hole is never exactly in heat.** If three different energies of the radiation occur, no single temperature turns the own time of a black hole into the outside time. The heat capacity of the hole is finite, and that leaves a trace in the time. -/
theorem never {C : Matrix ρ η ℂ} {G m : ℝ} (hG : G ≠ 0) {r q u : ρ} {h k l : η} (hr : C r h ≠ 0) (hq : C q k ≠ 0) (hu : C u l ≠ 0) (rq : e r ≠ e q) (ru : e r ≠ e u) (qu : e q ≠ e u) (β : ℝ) :
    ¬ ∀ t, ∃ c : ℂ, given (fun r => Real.exp (m + 4 * Real.pi * G * (M - e r) ^ 2)) t * C = c • (out e (β * t) * C) := by
  rw [heat]
  intro all
  have a := all r q h k hr hq
  have b := all r u h l hr hu
  simp only [Real.log_exp] at a b
  have k0 : 4 * Real.pi * G ≠ 0 := by have := Real.pi_ne_zero; positivity
  have a' : (e r - e q) * (4 * Real.pi * G * (e r + e q - 2 * M) + β) = 0 := by linear_combination a
  have b' : (e r - e u) * (4 * Real.pi * G * (e r + e u - 2 * M) + β) = 0 := by linear_combination b
  have a2 := (mul_eq_zero.mp a').resolve_left (sub_ne_zero.mpr rq)
  have b2 := (mul_eq_zero.mp b').resolve_left (sub_ne_zero.mpr ru)
  have c : 4 * Real.pi * G * (e q - e u) = 0 := by linear_combination a2 - b2
  exact (mul_ne_zero k0 (sub_ne_zero.mpr qu)) c

#print axioms Most.some
#print axioms cancel
#print axioms markov
#print axioms unit_sq
#print axioms reduced
#print axioms pairs
#print axioms spread
#print axioms even_sum
#print axioms fixed
#print axioms average
#print axioms mean_sum
#print axioms typical
#print axioms compare
#print axioms level_sq
#print axioms chances
#print axioms occurs
#print axioms square_eq
#print axioms time
#print axioms hole
#print axioms stage
#print axioms heat
#print axioms never
end Radiates
