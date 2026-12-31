import Radiates

/- **When more than half has been radiated.** The page before needs a hole that is larger than its radiation, counted in states. Here the radiation is larger. For most choices of signs the own time of the radiation then follows the entropy of the radiation itself; minus the logarithm of the weight is minus this entropy. More energy in the radiation means a lower own energy. So the own time of the radiation runs against the outside time. It turns around when the two parts have equally many states. When the hole is gone, there is no time between the two parts. -/
namespace Halfway
open scoped ComplexConjugate Matrix
open Nearly Ownclock Shell Radiates

variable {ρ η : Type*} [Fintype ρ] [Fintype η] [DecidableEq ρ] [DecidableEq η]

/-- **The own time is stable, seen from the second part.** The own movement of the first part is also close to a movement by weights `σ` of the second part. This is the statement for each state `h` of the second part. -/
theorem second {C : Matrix ρ η ℂ} {V : Matrix ρ ρ ℂ} {p : ρ → ℝ} (w : Weighs (C * Cᴴ) V p) {σ : η → ℝ} (pos : ∀ h, 0 ≤ σ h) (covers : ∀ h, σ h = 0 → ∀ r, C r h = 0) (t : ℝ) (h : η) : ∑ r, ‖(own V p t * C - C * given σ t) r h‖ ^ 2 ≤ t ^ 2 * off Cᵀ σ h := by
  obtain ⟨U, q, u⟩ := weighs Cᴴ
  rw [Matrix.conjTranspose_conjTranspose] at u
  have flip : Cᵀᴴ = Cᴴᵀ := rfl
  have back : Uᴴᵀᴴ = Uᵀ := by rw [show Uᴴᵀᴴ = Uᴴᴴᵀ from rfl, Matrix.conjTranspose_conjTranspose]
  have v : Weighs (Cᵀ * Cᵀᴴ) Uᴴᵀ q := by
    refine ⟨?_, ?_, ?_, u.pos⟩
    · rw [back, ← Matrix.transpose_mul, u.left, Matrix.transpose_one]
    · rw [back, ← Matrix.transpose_mul, u.right, Matrix.transpose_one]
    · rw [back, flip, ← Matrix.transpose_mul, u.is, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have o : own Uᴴᵀ q t = (own U q t)ᵀ := by rw [own, own, back, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have n := each v pos (fun h z r => covers h z r) t h
  have g : given σ t = (given σ t)ᵀ := by rw [given, Matrix.diagonal_transpose]
  rwa [o, g, ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_sub, ← across w u] at n

variable (e : ρ → ℝ) (ε : η → ℝ) (M : ℝ)

/-- The two parts change places. -/
def swap : (ρ × η → ℤˣ) ≃ (η × ρ → ℤˣ) := Equiv.arrowCongr (Equiv.prodComm ρ η) (Equiv.refl _)

omit [Fintype ρ] [Fintype η] [DecidableEq ρ] [DecidableEq η] in
theorem swapped (a : ℝ → ℝ) (s : ρ × η → ℤˣ) : signed (even ε e M fun y => a (M - y)) (swap s) = (signed (even e ε M a) s)ᵀ := by
  ext h r
  rw [Matrix.transpose_apply, signed, signed, show swap s (h, r) = s (r, h) from rfl, even, even, add_comm]
  split_ifs with g
  · rw [show M - ε h = e r by linarith]
  · rfl

omit [Fintype ρ] [DecidableEq ρ] [DecidableEq η] in
/-- The two parts of a pair with the total energy `M` count each other. -/
theorem counts [Fintype ρ] {r : ρ} {h : η} (f : e r + ε h = M) : holes ε e M h = rays e r ∧ rays ε h = holes e ε M r := by
  rw [holes, rays, rays, holes]
  constructor <;> congr 1 <;> ext q <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> constructor <;> intro g <;> linarith

/-- The average distance, seen from the state `h` of the hole. -/
theorem average' (a : ℝ → ℝ) (h : η) : mean (fun s : ρ × η → ℤˣ => off (signed (even e ε M a) s)ᵀ (fun h => a (M - ε h) ^ 2 * holes ε e M h) h) ≤ a (M - ε h) ^ 2 * rays ε h := by
  refine le_of_eq_of_le ?_ (average ε e M (fun y => a (M - y)) h)
  have k := Equiv.sum_comp swap fun s : η × ρ → ℤˣ => off (signed (even ε e M fun y => a (M - y)) s) (fun h => a (M - ε h) ^ 2 * holes ε e M h) h
  simp only [swapped] at k
  rw [mean, mean, k, Fintype.card_congr (swap (ρ := ρ) (η := η))]

omit [Fintype η] [DecidableEq ρ] [DecidableEq η] in
/-- The weights of the hole's states are not zero where the state is not. -/
theorem covers (a : ℝ → ℝ) (s : ρ × η → ℤˣ) (h : η) (z : a (M - ε h) ^ 2 * (holes ε e M h : ℝ) = 0) (r : ρ) : signed (even e ε M a) s r h = 0 := by
  have q := even_sum ε e M (fun y => a (M - y)) h
  rw [z] at q
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp q r (Finset.mem_univ r)
  have x : signed (even ε e M fun y => a (M - y)) (swap s) h r = 0 := by rw [signed, pow_eq_zero_iff two_ne_zero |>.mp this, mul_zero, Complex.ofReal_zero]
  rwa [swapped] at x

omit [DecidableEq η] in
/-- **The own movement keeps the total energy.** -/
theorem keeps {C : Matrix ρ η ℂ} (s : Fixed e ε M C) {V : Matrix ρ ρ ℂ} {p : ρ → ℝ} (w : Weighs (C * Cᴴ) V p) (t : ℝ) : Fixed e ε M (own V p t * C) := by
  intro r h n
  by_contra c
  set D : Matrix ρ ρ ℂ := Matrix.diagonal fun q => if e q + ε h = M then 1 else 0 with hD
  have com : C * Cᴴ * D = D * (C * Cᴴ) := by
    ext q u
    rw [hD, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases z : (C * Cᴴ) q u = 0
    · rw [z, zero_mul, mul_zero]
    · rw [Matrix.mul_apply] at z
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
      have x := s q k (left_ne_zero_of_mul hk)
      have y := s u k fun g => right_ne_zero_of_mul hk (by rw [Matrix.conjTranspose_apply, g, star_zero])
      rw [show e q = e u by linarith, mul_comm]
  have same : (D * (own V p t * C)) r h = (own V p t * C) r h := by
    rw [← Matrix.mul_assoc, ← respects w com, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hD, Matrix.diagonal_mul]
    by_cases z : C q h = 0
    · rw [z, mul_zero]
    · rw [if_pos (s q h z), one_mul]
  rw [hD, Matrix.diagonal_mul, if_neg c, zero_mul] at same
  exact n same.symm

/-- **The whole evaporation in one state.** The amplitude `a x` for the energy `x` of the radiation can be anything. So the state can contain all stages, from a hole without radiation to radiation with a small hole. For all but a share `δ` of the choices of signs, the own movement of the radiation is the movement by the weights `a² * max holes rays`. So the larger of the two numbers of states counts, separately for each energy of the radiation. While the hole has more states, minus the logarithm of the weight grows with the energy of the radiation. When the radiation has more states, it falls. The square of the error is at most `t² / δ` times a sum. For each energy, this sum has the chance of the energy times the smaller number of states divided by the larger one. -/
theorem whole (a : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Most δ fun s : ρ × η → ℤˣ => ∀ V p, Weighs (signed (even e ε M a) s * (signed (even e ε M a) s)ᴴ) V p → ∀ t,
      size (own V p t * signed (even e ε M a) s - given (fun r => a (e r) ^ 2 * max (holes e ε M r : ℝ) (rays e r)) t * signed (even e ε M a) s) ≤
        |t| * √((∑ r ∈ Finset.univ.filter (fun r => rays e r ≤ holes e ε M r), a (e r) ^ 2 * rays e r + ∑ h ∈ Finset.univ.filter (fun h => rays ε h < holes ε e M h), a (M - ε h) ^ 2 * rays ε h) / δ) := by
  have pos : ∀ r, 0 ≤ a (e r) ^ 2 * (holes e ε M r : ℝ) := fun r => by positivity
  have pos' : ∀ h, 0 ≤ a (M - ε h) ^ 2 * (holes ε e M h : ℝ) := fun h => by positivity
  set early := Finset.univ.filter fun r => rays e r ≤ holes e ε M r with early_def
  set late := Finset.univ.filter fun h => rays ε h < holes ε e M h with late_def
  have avg : mean (fun s : ρ × η → ℤˣ => ∑ r ∈ early, off (signed (even e ε M a) s) (fun r => a (e r) ^ 2 * holes e ε M r) r + ∑ h ∈ late, off (signed (even e ε M a) s)ᵀ (fun h => a (M - ε h) ^ 2 * holes ε e M h) h)
      ≤ ∑ r ∈ early, a (e r) ^ 2 * rays e r + ∑ h ∈ late, a (M - ε h) ^ 2 * rays ε h := by
    rw [mean, Finset.sum_add_distrib, add_div]
    exact add_le_add (mean_sum early (average e ε M a)) (mean_sum late (average' e ε M a))
  obtain ⟨B, hB, good⟩ := markov (fun s => add_nonneg (Finset.sum_nonneg fun r _ => off_nonneg (signed (even e ε M a) s) pos r) (Finset.sum_nonneg fun h _ => off_nonneg (signed (even e ε M a) s)ᵀ pos' h)) hδ avg
  refine ⟨B, hB, fun s hs V p w t => ?_⟩
  set C := signed (even e ε M a) s with hC
  have fx : Fixed e ε M C := fixed e ε M a s
  have nn : 0 ≤ ∑ r ∈ early, a (e r) ^ 2 * (rays e r : ℝ) + ∑ h ∈ late, a (M - ε h) ^ 2 * (rays ε h : ℝ) := add_nonneg (Finset.sum_nonneg fun r _ => by positivity) (Finset.sum_nonneg fun h _ => by positivity)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_abs, Real.sq_sqrt (div_nonneg nn hδ.le)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (good s hs) (sq_nonneg t))
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, size_sq, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun r => rays e r ≤ holes e ε M r]
  refine add_le_add (Finset.sum_le_sum fun r hr => ?_) ?_
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun h _ => ?_)) (each w pos (fun r z h => ?_) t r)
    · rw [Matrix.sub_apply, Matrix.sub_apply, given, given, Matrix.diagonal_mul, Matrix.diagonal_mul, max_eq_left (Nat.cast_le.mpr (Finset.mem_filter.mp hr).2)]
    · rw [← even_sum] at z
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp z h (Finset.mem_univ h)
      rw [hC, signed, pow_eq_zero_iff two_ne_zero |>.mp this, mul_zero, Complex.ofReal_zero]
  · refine le_trans ?_ (Finset.sum_le_sum fun h _ => second w pos' (fun h z r => covers e ε M a s h z r) t h)
    rw [Finset.sum_comm, late_def, Finset.sum_filter fun h => rays ε h < holes ε e M h]
    refine Finset.sum_le_sum fun h _ => ?_
    have term : ∀ r ∈ Finset.univ.filter (fun r => ¬rays e r ≤ holes e ε M r), ‖(own V p t * C - given (fun r => a (e r) ^ 2 * max (holes e ε M r : ℝ) (rays e r)) t * C) r h‖ ^ 2 ≤ if rays ε h < holes ε e M h then ‖(own V p t * C - C * given (fun h => a (M - ε h) ^ 2 * holes ε e M h) t) r h‖ ^ 2 else 0 := fun r hr => by
      have l := not_le.mp (Finset.mem_filter.mp hr).2
      by_cases f : e r + ε h = M
      · have c := counts e ε M f
        rw [c.1, c.2, if_pos l, Matrix.sub_apply, Matrix.sub_apply, given, given, Matrix.diagonal_mul, Matrix.mul_diagonal, max_eq_right (Nat.cast_le.mpr l.le), show M - ε h = e r by linarith, c.1, mul_comm (C r h)]
      · have z1 : C r h = 0 := by_contra fun n => f (fx r h n)
        have z2 : (own V p t * C) r h = 0 := by_contra fun n => f (keeps e ε M fx w t r h n)
        rw [Matrix.sub_apply, z2, given, Matrix.diagonal_mul, z1, mul_zero, sub_zero, norm_zero, zero_pow two_ne_zero]
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
    refine (Finset.sum_le_sum term).trans ?_
    split_ifs
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    · simp

/-- **The own time turns around.** Let every pair with the total energy `M` have the same chance, and let the radiation have at least as many states as the hole at every energy. Let the entropy of the radiation, the logarithm of the number of its states, grow by `β` times its energy, up to the error `g r`. Then for all but a share `δ` of the choices of signs the own movement of the radiation for the time `t` is the movement by the outside time `-β * t`. Compare `Radiates.time`, where the hole is larger and the sign is the other one. -/
theorem turned {β m δ : ℝ} {g : ρ → ℝ} (hδ : 0 < δ) (some_ : 0 < ∑ r, (holes e ε M r : ℝ)) (larger : ∀ r, holes e ε M r < rays e r) (is : ∀ r, |Real.log (rays e r) - (m + β * e r)| ≤ g r) :
    Most δ fun s : ρ × η → ℤˣ => ∀ V p, Weighs (equal e ε M s * (equal e ε M s)ᴴ) V p → ∀ t, ∃ c : ℂ, ‖c‖ = 1 ∧
      size (own V p t * equal e ε M s - c • (out e (-β * t) * equal e ε M s)) ≤ |t| * (√((∑ h, (rays ε h : ℝ)) / (δ * ∑ r, (holes e ε M r : ℝ))) + √(square e ε M g)) := by
  obtain ⟨B, hB, good⟩ := whole e ε M (level e ε M) hδ
  refine ⟨B, hB, fun s hs V p w t => ?_⟩
  refine ⟨Complex.exp ((t * (m - Real.log (∑ r, (holes e ε M r : ℝ))) : ℝ) * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
  have a := good s hs V p w t
  have b := compare (e := e) (C := equal e ε M s) (σ := fun r => level e ε M (e r) ^ 2 * max (holes e ε M r : ℝ) (rays e r)) (g := g) (β := -β) (m := m - Real.log (∑ r, (holes e ε M r : ℝ))) (fun r h z => by
    have n : rays e r ≠ 0 := Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩)
    beta_reduce
    rw [max_eq_right (Nat.cast_le.mpr (larger r).le), level_sq, Real.log_mul (inv_ne_zero some_.ne') (Nat.cast_ne_zero.mpr n), Real.log_inv]
    have := is r
    rwa [show -Real.log (∑ r, (holes e ε M r : ℝ)) + Real.log (rays e r) - (m - Real.log (∑ r, (holes e ε M r : ℝ)) - -β * e r) = Real.log (rays e r) - (m + β * e r) by ring]) t
  rw [square_eq] at b
  have q : (∑ r ∈ Finset.univ.filter (fun r => rays e r ≤ holes e ε M r), level e ε M (e r) ^ 2 * (rays e r : ℝ) + ∑ h ∈ Finset.univ.filter (fun h => rays ε h < holes ε e M h), level e ε M (M - ε h) ^ 2 * (rays ε h : ℝ)) / δ ≤ (∑ h, (rays ε h : ℝ)) / (δ * ∑ r, (holes e ε M r : ℝ)) := by
    have l : ∀ y, level e ε M y ^ 2 = (∑ r, (holes e ε M r : ℝ))⁻¹ := fun y => by rw [level, inv_pow, Real.sq_sqrt some_.le]
    simp only [l]
    rw [Finset.filter_false_of_mem fun r _ => not_le.mpr (larger r), Finset.sum_empty, zero_add, ← Finset.mul_sum, inv_mul_eq_div, div_div, mul_comm δ]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _) (by positivity)
  refine (size_le _ (given (fun r => level e ε M (e r) ^ 2 * max (holes e ε M r : ℝ) (rays e r)) t * equal e ε M s) _).trans ?_
  rw [mul_add]
  exact add_le_add (a.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt q) (abs_nonneg t))) b

variable {e ε M} {C : Matrix ρ η ℂ}

/-- **When the hole is gone.** One state is left of it. Then neither the own movement nor the outside time changes anything between the two parts, in every state with a fixed total energy. A time must then be looked for between parts of the radiation. -/
theorem gone [Unique η] (s : Fixed e ε M C) {V : Matrix ρ ρ ℂ} {p : ρ → ℝ} (w : Weighs (C * Cᴴ) V p) (t : ℝ) : (∃ c : ℂ, own V p t * C = c • C) ∧ ∃ c : ℂ, out e t * C = c • C := by
  constructor
  · obtain ⟨U, q, u⟩ := weighs Cᴴ
    rw [Matrix.conjTranspose_conjTranspose] at u
    refine ⟨own U q t default default, ?_⟩
    rw [across w u]
    ext r h
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.smul_apply, smul_eq_mul, mul_comm, Unique.eq_default h]
  · refine still.mpr (fun r q h k a b => ?_) t
    have x := s r h a
    have y := s q k b
    rw [Unique.eq_default h] at x
    rw [Unique.eq_default k] at y
    linarith

#print axioms second
#print axioms swapped
#print axioms counts
#print axioms average'
#print axioms covers
#print axioms keeps
#print axioms whole
#print axioms turned
#print axioms gone
end Halfway
