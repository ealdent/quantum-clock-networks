import Nearly
import Howmany
import Manytimes

/- **A pair with one total energy.** A real black hole has one side. It is a pair together with what it has radiated. The energy `e r` of the radiation and the energy `ε h` of the hole add up to one fixed total energy `M`, and nothing else is demanded here. The state `C` can be any state that obeys this. The page says when such a pair contains a time, what one part alone shows of it, how many moments there are and how fine they can be. -/
namespace Shell
open scoped ComplexConjugate Matrix
open Nearly

variable {ρ η : Type*} [Fintype ρ] [Fintype η] [DecidableEq ρ] [DecidableEq η]

/-- Only pairs with the total energy `M` occur in the state. -/
def Fixed (e : ρ → ℝ) (ε : η → ℝ) (M : ℝ) (C : Matrix ρ η ℂ) : Prop := ∀ r h, C r h ≠ 0 → e r + ε h = M

/-- The movement by the outside time `t` of a part with the energies `e`. -/
noncomputable def out (e : ρ → ℝ) (t : ℝ) : Matrix ρ ρ ℂ := Matrix.diagonal fun r => Complex.exp ((-(t * e r) : ℝ) * Complex.I)

variable {e : ρ → ℝ} {ε : η → ℝ} {M : ℝ} {C : Matrix ρ η ℂ}

/-- **The whole never changes.** If the radiation and the hole both move by the outside time `t`, the state stays the same up to a phase. -/
theorem rest (s : Fixed e ε M C) (t : ℝ) : out e t * C * out ε t = Complex.exp ((-(t * M) : ℝ) * Complex.I) • C := by
  ext r h
  rw [out, out, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases z : C r h = 0
  · rw [z]; simp
  · rw [← s r h z, mul_right_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring

omit [Fintype η] [DecidableEq η] in
theorem out_norm (e : ρ → ℝ) (t : ℝ) (r : ρ) (h : η) (C : Matrix ρ η ℂ) : (out e t * C) r h = Complex.exp ((-(t * e r) : ℝ) * Complex.I) * C r h := by rw [out, Matrix.diagonal_mul]

omit [DecidableEq η] in
/-- **The radiation alone shows nothing.** What the radiation looks like without the hole is the same at every moment. This holds for every state with one total energy, heat or not. -/
theorem blind (s : Fixed e ε M C) (t : ℝ) : (out e t * C) * (out e t * C)ᴴ = C * Cᴴ := by
  ext r q
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, out_norm, out_norm]
  by_cases a : C r h = 0
  · rw [a]; simp
  by_cases b : C q h = 0
  · rw [b]; simp
  have same : e r = e q := by linarith [s r h a, s q h b]
  have u : Complex.exp ((-(t * e q) : ℝ) * Complex.I) * star (Complex.exp ((-(t * e q) : ℝ) * Complex.I)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; simp
  rw [same, star_mul']
  linear_combination (C r h * star (C q h)) * u

omit [Fintype η] [DecidableEq η] in
/-- **When there is a time between the two parts.** The radiation really moves relative to the hole exactly if two different energies of the radiation occur in the state. If each part has a fixed energy of its own, there is no time. -/
theorem still : (∀ t, ∃ c : ℂ, out e t * C = c • C) ↔ ∀ r q h k, C r h ≠ 0 → C q k ≠ 0 → e r = e q := by
  constructor
  · intro all r q h k a b
    by_contra ne
    have d : e r - e q ≠ 0 := sub_ne_zero.mpr ne
    obtain ⟨c, hc⟩ := all (Real.pi / (e r - e q))
    have x : ∀ x y, C x y ≠ 0 → Complex.exp ((-(Real.pi / (e r - e q) * e x) : ℝ) * Complex.I) = c := fun x y h => by
      have := congrFun (congrFun hc x) y
      rw [out, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at this
      exact mul_right_cancel₀ h this
    have p := (x r h a).trans (x q k b).symm
    have m : Complex.exp ((-(Real.pi / (e r - e q) * e q) : ℝ) * Complex.I) = -Complex.exp ((-(Real.pi / (e r - e q) * e r) : ℝ) * Complex.I) := by
      rw [← Complex.exp_add_pi_mul_I]
      congr 1
      rw [← add_mul, ← Complex.ofReal_add]
      congr 2
      field_simp
      ring
    rw [m] at p
    have z : (2 : ℂ) * Complex.exp ((-(Real.pi / (e r - e q) * e r) : ℝ) * Complex.I) = 0 := by linear_combination p
    exact (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) z
  · intro same t
    by_cases z : ∃ r h, C r h ≠ 0
    · obtain ⟨r, h, a⟩ := z
      refine ⟨Complex.exp ((-(t * e r) : ℝ) * Complex.I), ?_⟩
      ext q k
      rw [out, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
      by_cases b : C q k = 0
      · rw [b, mul_zero, mul_zero]
      · rw [same r q h k a b]
    · push_neg at z
      exact ⟨1, by ext q k; rw [out, Matrix.diagonal_mul, Matrix.smul_apply, z q k, smul_zero, mul_zero]⟩

/-- The chance that the radiation is in the state `r`. -/
noncomputable def chance (C : Matrix ρ η ℂ) (r : ρ) : ℝ := ∑ h, ‖C r h‖ ^ 2

/-- What the moments at the outside times `s` and `t` have in common. -/
noncomputable def common (e : ρ → ℝ) (C : Matrix ρ η ℂ) (s t : ℝ) : ℂ := ∑ r, ∑ h, conj ((out e s * C) r h) * (out e t * C) r h

omit [DecidableEq η] in
/-- It depends only on the chances of the energies of the radiation. -/
theorem overlap (e : ρ → ℝ) (C : Matrix ρ η ℂ) (s t : ℝ) : common e C s t = ∑ r, (chance C r : ℂ) * Complex.exp ((e r * (s - t) : ℝ) * Complex.I) := by
  rw [common]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [chance, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [out_norm, out_norm, map_mul, ← Complex.exp_conj]
  have a : ((‖C r h‖ ^ 2 : ℝ) : ℂ) = conj (C r h) * C r h := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have b : Complex.exp ((e r * (s - t) : ℝ) * Complex.I) = Complex.exp (conj ((-(s * e r) : ℝ) * Complex.I : ℂ)) * Complex.exp ((-(t * e r) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [a, b]
  ring

omit [DecidableEq η] in
/-- **The finest time.** The radiation has an energy between `0` and `X`. Then two moments that are less than `π / X` apart always have something in common. For a black hole with all its energy `X = M`, no two moments that are closer than `π / M` can be told apart for certain. -/
theorem finest {X : ℝ} (lo : ∀ r, 0 ≤ e r) (hi : ∀ r, e r ≤ X) (some_ : ∃ r h, C r h ≠ 0) {s t : ℝ} (near : |s - t| * X < Real.pi) : common e C s t ≠ 0 := by
  intro z
  have q : (Complex.exp ((-((s - t) * X / 2) : ℝ) * Complex.I) * common e C s t).re = ∑ r, chance C r * Real.cos ((s - t) * (e r - X / 2)) := by
    rw [overlap, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_left_comm, ← Complex.exp_add, Complex.re_ofReal_mul, ← Complex.exp_ofReal_mul_I_re]
    congr 3
    push_cast
    ring
  rw [z, mul_zero, Complex.zero_re] at q
  have pos : ∀ r, 0 < Real.cos ((s - t) * (e r - X / 2)) := fun r => by
    have b : |(s - t) * (e r - X / 2)| < Real.pi / 2 := by
      rw [abs_mul]
      have : |e r - X / 2| ≤ X / 2 := abs_le.mpr ⟨by linarith [lo r], by linarith [hi r]⟩
      calc _ ≤ |s - t| * (X / 2) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ < _ := by linarith
    exact Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp b).1, (abs_lt.mp b).2⟩
  obtain ⟨r, h, a⟩ := some_
  have c : ∀ r, 0 ≤ chance C r := fun r => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have big : 0 < ∑ r, chance C r * Real.cos ((s - t) * (e r - X / 2)) := by
    refine Finset.sum_pos' (fun r _ => mul_nonneg (c r) (pos r).le) ⟨r, Finset.mem_univ r, mul_pos ?_ (pos r)⟩
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨h, Finset.mem_univ h, pow_pos (norm_pos_iff.mpr a) 2⟩
  exact big.ne q

/-- The energies of the radiation, each one counted once. -/
abbrev Energies (e : ρ → ℝ) := {x : ℝ // x ∈ Finset.univ.image e}

/-- The chance that the radiation has the energy `x`. -/
noncomputable def share (e : ρ → ℝ) (C : Matrix ρ η ℂ) (x : Energies e) : ℝ := ∑ r ∈ Finset.univ.filter (e · = x.1), chance C r

omit [DecidableEq ρ] [DecidableEq η] in
theorem gather (e : ρ → ℝ) (C : Matrix ρ η ℂ) (g : ℝ → ℂ) : ∑ r, (chance C r : ℂ) * g (e r) = ∑ x : Energies e, (share e C x : ℂ) * g x.1 := by
  have h := Finset.sum_coe_sort (Finset.univ.image e) fun x => ((∑ r ∈ Finset.univ.filter (e · = x), chance C r : ℝ) : ℂ) * g x
  refine Eq.trans ?_ h.symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := e) (t := Finset.univ.image e) fun r _ => Finset.mem_image_of_mem e (Finset.mem_univ r)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]

omit [DecidableEq η] in
/-- **How many moments there are at most.** Any two of `K` moments have at most `δ` in common. Then `K * ∑ w² ≤ 1 + (K - 1) * δ`, where the `w` are the chances of the different energies of the radiation. It does not matter how many states have the same energy. -/
theorem most (one : ∑ r, chance C r = 1) {J : Type*} [Fintype J] [Nonempty J] (t : J → ℝ) {δ : ℝ} (differ : ∀ i j, i ≠ j → ‖common e C (t i) (t j)‖ ^ 2 ≤ δ) :
    (Fintype.card J : ℝ) * ∑ x, share e C x ^ 2 ≤ 1 + ((Fintype.card J : ℝ) - 1) * δ := by
  have c : ∀ i j, common e C (t i) (t j) = Howmany.common (share e C) (fun x i => Complex.exp ((-(t i * x.1) : ℝ) * Complex.I)) i j := fun i j => by
    rw [overlap, gather e C fun y => Complex.exp ((y * (t i - t j) : ℝ) * Complex.I), Howmany.common]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 2
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have total : ∑ x, share e C x = 1 := by
    have := gather e C fun _ => 1
    simp only [mul_one] at this
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, one] at this
    exact (Complex.ofReal_injective this).symm
  exact Howmany.most (P := share e C) (z := fun x i => Complex.exp ((-(t i * x.1) : ℝ) * Complex.I)) (fun x => Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) total (fun _ _ => Complex.norm_exp_ofReal_mul_I _) (fun i j h => by rw [← c]; exact differ i j h) Fintype.card_pos

omit [DecidableEq η] in
/-- **And there really are many.** For every number `K` there are `K` outside times such that any two of the moments have at most about `(K - 1) * ∑ w²` in common. -/
theorem many (e : ρ → ℝ) (C : Matrix ρ η ℂ) {κ : ℝ} (hκ : 0 < κ) (K : ℕ) : ∃ t : ℕ → ℝ, ∀ i j, i < K → j < K → i ≠ j → ‖common e C (t i) (t j)‖ ^ 2 ≤ ((K : ℝ) - 1) * (∑ x, share e C x ^ 2 + κ) := by
  obtain ⟨t, ht⟩ := Manytimes.many (P := share e C) (E := fun x => x.1) (fun x => Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) Subtype.val_injective hκ K
  refine ⟨t, fun i j hi hj ne => ?_⟩
  rw [overlap, gather e C fun y => Complex.exp ((y * (t i - t j) : ℝ) * Complex.I)]
  exact ht i j hi hj ne

#print axioms rest
#print axioms out_norm
#print axioms blind
#print axioms still
#print axioms overlap
#print axioms finest
#print axioms gather
#print axioms most
#print axioms many
end Shell
