import Example

/- The reading of the source. Riakhovskiy's note calls two divisions the
   same when they differ by "unitaries preserving C, τ0 and Ω up to a
   phase". `Divisions.Equivalent` takes the unitary to commute with the
   constraint and to keep `Ω` up to a phase, and to carry the one
   division to the other. The other reading takes the unitary itself to
   be a clock part times a part of the rest. Here the two readings are
   told apart in the example with two levels. When `Ω` has the same
   amplitude at the two energies, the exchange of the two energies is a
   symmetry of the constraint that keeps `Ω`. The first division and the
   division moved by the exchange show the same vector, and the proof in
   the source counts vectors. They are equivalent in the reading taken,
   and they are not the same in the other reading. -/
namespace Reading
open Matrix Divisions Change Example
open scoped Kronecker

section Any
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m n : ι → ℕ) (ε : ι → ℝ)

/-- The other reading of the source's phrase: the unitary that carries
    one division to the other is itself a clock part `a` times a part `b`
    of the rest, it commutes with the constraint and it keeps `Ω` up to a
    phase. -/
def Literal (Ω : Levels m × Levels n → ℂ)
    (W₁ W₂ : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ) : Prop :=
  ∃ a ∈ unitaryGroup (Levels m) ℂ, ∃ b ∈ unitaryGroup (Levels n) ℂ,
    ∃ u ∈ unitaryGroup (Levels m) ℂ, ∃ v ∈ unitaryGroup (Levels n) ℂ, ∃ c : ℂ,
      constraint m n ε * (a ⊗ₖ b) = (a ⊗ₖ b) * constraint m n ε ∧
      (a ⊗ₖ b) * W₁ = W₂ * (u ⊗ₖ v) ∧ star c * c = 1 ∧
      (a ⊗ₖ b) *ᵥ Ω = c • Ω

/-- Divisions that are the same in the other reading are equivalent. -/
theorem literal_equivalent (Ω : Levels m × Levels n → ℂ)
    (W₁ W₂ : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ)
    (h : Literal m n ε Ω W₁ W₂) : Equivalent m n ε Ω W₁ W₂ := by
  obtain ⟨a, ha, b, hb, u, hu, v, hv, c, cc, e, hc, o⟩ := h
  exact ⟨a ⊗ₖ b, kronecker_mem_unitary ha hb, u, hu, v, hv, c, cc, e, hc, o⟩

/-- A division moved by a symmetry of the constraint is admissible. -/
theorem symmetry_admissible (M : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ)
    (hM : M ∈ unitaryGroup (Levels m × Levels n) ℂ)
    (c : constraint m n ε * M = M * constraint m n ε) : Admissible m n ε M :=
  ⟨hM, Kernel.energy m ε, Kernel.energy n (-ε), energy_hermitian ε m, energy_hermitian (-ε) n,
    rfl, rfl, Splits.admissible_of_commutes _ _ M hM c⟩

end Any

/-- The two physical pairs of levels change places: both parts at the
    first energy, and both at the second. The other pairs stay. -/
def trade : Levels one × Levels one ≃ Levels one × Levels one :=
  Equiv.swap (lvl 0, lvl 0) (lvl 1, lvl 1)

/-- The exchange of the two energies, as a matrix on pairs of levels. -/
def exchange : Matrix (Levels one × Levels one) (Levels one × Levels one) ℂ :=
  Matrix.of fun x y => if y = trade x then 1 else 0

theorem trade_trade (x : Levels one × Levels one) : trade (trade x) = x :=
  Equiv.swap_apply_self _ _ x

/-- The exchange moves the rows of a matrix. -/
theorem exchange_mul (X : Matrix (Levels one × Levels one) (Levels one × Levels one) ℂ)
    (x y : Levels one × Levels one) : (exchange * X) x y = X (trade x) y := by
  rw [Matrix.mul_apply]
  simp [exchange]

theorem exchange_star : star exchange = exchange := by
  ext x y
  rw [star_apply]
  unfold exchange
  simp only [of_apply]
  by_cases h : y = trade x
  · have h' : x = trade y := by rw [h, trade_trade]
    rw [if_pos h, if_pos h', star_one]
  · have h' : ¬ x = trade y := fun e => h (by rw [e, trade_trade])
    rw [if_neg h, if_neg h', star_zero]

/-- The exchange is unitary. -/
theorem exchange_unitary : exchange ∈ unitaryGroup (Levels one × Levels one) ℂ := by
  rw [mem_unitaryGroup_iff', exchange_star]
  ext x y
  rw [exchange_mul, one_apply]
  unfold exchange
  simp only [of_apply, trade_trade]
  exact if_congr eq_comm rfl rfl

/-- The constraint of the example is diagonal. -/
theorem constraint_eq : constraint one one ε = diagonal fun k : Levels one × Levels one =>
    ((ε k.1.1 : ℝ) : ℂ) + (((-ε) k.2.1 : ℝ) : ℂ) := by
  unfold constraint Kernel.energy
  exact Splits.constraint_diagonal _ _

/-- The exchange keeps the value of the constraint on every pair. -/
theorem level (x : Levels one × Levels one) :
    ((ε (trade x).1.1 : ℝ) : ℂ) + (((-ε) (trade x).2.1 : ℝ) : ℂ)
      = ((ε x.1.1 : ℝ) : ℂ) + (((-ε) x.2.1 : ℝ) : ℂ) := by
  unfold trade
  rw [Equiv.swap_apply_def]
  split_ifs with h h'
  · subst h
    simp [lvl]
  · subst h'
    simp [lvl]
  · rfl

/-- The exchange commutes with the constraint. -/
theorem exchange_commutes :
    constraint one one ε * exchange = exchange * constraint one one ε := by
  rw [constraint_eq]
  ext x y
  rw [exchange_mul, diagonal_mul]
  unfold exchange
  simp only [of_apply, diagonal_apply]
  by_cases h : y = trade x
  · rw [if_pos h, if_pos h.symm, mul_one, level]
  · rw [if_neg h, if_neg (fun e => h e.symm), mul_zero]

/-- The exchange keeps a vector with the same amplitude at the two
    energies. -/
theorem exchange_keeps (Ω : Levels one × Levels one → ℂ)
    (h : Ω (lvl 0, lvl 0) = Ω (lvl 1, lvl 1)) : exchange *ᵥ Ω = Ω := by
  funext x
  have e : (exchange *ᵥ Ω) x = Ω (trade x) := by
    show ∑ j, exchange x j * Ω j = Ω (trade x)
    simp [exchange]
  rw [e]
  unfold trade
  rw [Equiv.swap_apply_def]
  split_ifs with a b
  · rw [a, h]
  · rw [b, h]
  · rfl

/-- **No clock part times a part of the rest does the work of the
    exchange.** For any vector, the first division and the division
    moved by the exchange are not the same in the other reading. -/
theorem not_literal (Ω : Levels one × Levels one → ℂ) :
    ¬ Literal one one ε Ω 1 exchange := by
  rintro ⟨a, ha, b, hb, u, -, v, -, c, cc, e, -, -⟩
  haveI : Nonempty (Levels one) := ⟨lvl 0⟩
  obtain ⟨ca, cb⟩ :=
    (Splits.product_iff (Kernel.energy one ε) a (Kernel.energy one (-ε)) b ha hb).mp cc
  have e0 : ((ε (lvl 0).1 : ℝ) : ℂ) = 0 := by simp [lvl]
  have e1 : ((ε (lvl 1).1 : ℝ) : ℂ) = 1 := by simp [lvl]
  have f0 : (((-ε) (lvl 0).1 : ℝ) : ℂ) = 0 := by simp [lvl]
  have f1 : (((-ε) (lvl 1).1 : ℝ) : ℂ) = -1 := by simp [lvl]
  have a01 : a (lvl 0) (lvl 1) = 0 := by
    have z : ((ε (lvl 0).1 : ℝ) : ℂ) * a (lvl 0) (lvl 1)
        = a (lvl 0) (lvl 1) * ((ε (lvl 1).1 : ℝ) : ℂ) := by
      have w := congrFun (congrFun ca (lvl 0)) (lvl 1)
      rwa [Kernel.energy, diagonal_mul, mul_diagonal] at w
    rw [e0, e1] at z
    linear_combination -z
  have b01 : b (lvl 0) (lvl 1) = 0 := by
    have z : (((-ε) (lvl 0).1 : ℝ) : ℂ) * b (lvl 0) (lvl 1)
        = b (lvl 0) (lvl 1) * (((-ε) (lvl 1).1 : ℝ) : ℂ) := by
      have w := congrFun (congrFun cb (lvl 0)) (lvl 1)
      rwa [Kernel.energy, diagonal_mul, mul_diagonal] at w
    rw [f0, f1] at z
    linear_combination z
  have a00 : a (lvl 0) (lvl 0) ≠ 0 := by
    intro z
    have r := congrFun (congrFun (mem_unitaryGroup_iff.mp ha) (lvl 0)) (lvl 0)
    rw [Matrix.mul_apply, sum_levels, z, a01, zero_mul, zero_mul, add_zero, one_apply_eq] at r
    exact zero_ne_one r
  have b00 : b (lvl 0) (lvl 0) ≠ 0 := by
    intro z
    have r := congrFun (congrFun (mem_unitaryGroup_iff.mp hb) (lvl 0)) (lvl 0)
    rw [Matrix.mul_apply, sum_levels, z, b01, zero_mul, zero_mul, add_zero, one_apply_eq] at r
    exact zero_ne_one r
  have b11 : b (lvl 1) (lvl 1) ≠ 0 := by
    intro z
    have r := congrFun (congrFun (mem_unitaryGroup_iff'.mp hb) (lvl 1)) (lvl 1)
    rw [Matrix.mul_apply, sum_levels, z, b01, mul_zero, mul_zero, add_zero, one_apply_eq] at r
    exact zero_ne_one r
  have key : ∀ x y : Levels one × Levels one,
      a x.1 y.1 * b x.2 y.2 = u (trade x).1 y.1 * v (trade x).2 y.2 := by
    intro x y
    have z := congrFun (congrFun e x) y
    rw [Matrix.mul_one, exchange_mul] at z
    exact z
  have t00 : trade (lvl 0, lvl 0) = (lvl 1, lvl 1) := Equiv.swap_apply_left _ _
  have t01 : trade (lvl 0, lvl 1) = (lvl 0, lvl 1) :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have E1 := key (lvl 0, lvl 0) (lvl 0, lvl 0)
  have E2 := key (lvl 0, lvl 0) (lvl 0, lvl 1)
  have E3 := key (lvl 0, lvl 1) (lvl 0, lvl 1)
  rw [t00] at E1 E2
  rw [t01] at E3
  dsimp only at E1 E2 E3
  have u10 : u (lvl 1) (lvl 0) ≠ 0 := fun z => mul_ne_zero a00 b00 (by rw [E1, z, zero_mul])
  have v11 : v (lvl 1) (lvl 1) ≠ 0 := fun z => mul_ne_zero a00 b11 (by rw [E3, z, mul_zero])
  rw [b01, mul_zero] at E2
  exact mul_ne_zero u10 v11 E2.symm

/-- The amplitude of the vector with the share `w` at each energy. -/
theorem amplitude (w : ℝ) (e : Fin 2) :
    model one one (lab w) (lvl e, lvl e) = ((Real.sqrt (![w, 1 - w] e) : ℝ) : ℂ) := by
  have first : lab w e ⟨0, lt_min Nat.one_pos Nat.one_pos⟩ = ![w, 1 - w] e := by
    unfold lab spike
    exact if_pos rfl
  rw [← first]
  exact (model_apply one one (lab w) e ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩).trans
    (diag_first Nat.one_pos Nat.one_pos (lab w e))

/-- A physical vector of length one with the same amplitude at the two
    energies. -/
theorem equal : ∃ Ω : Levels one × Levels one → ℂ, constraint one one ε *ᵥ Ω = 0 ∧
    star Ω ⬝ᵥ Ω = 1 ∧ Ω (lvl 0, lvl 0) = Ω (lvl 1, lvl 1) := by
  refine ⟨model one one (lab (1 / 2)), model_physical one one ε ε_injective _,
    model_unit one one _ (lab_mem _ (by norm_num) (by norm_num)), ?_⟩
  rw [amplitude, amplitude]
  norm_num

/-- **The two readings differ.** Let `Ω` have the same amplitude at the
    two energies. The first division and the division moved by the
    exchange are admissible. Seen from the two, `Ω` is the same vector.
    They are equivalent, and in the other reading they are not the
    same. -/
theorem differ (Ω : Levels one × Levels one → ℂ) (h : Ω (lvl 0, lvl 0) = Ω (lvl 1, lvl 1)) :
    Admissible one one ε 1 ∧ Admissible one one ε exchange ∧
      star (1 : Matrix (Levels one × Levels one) (Levels one × Levels one) ℂ) *ᵥ Ω
        = star exchange *ᵥ Ω ∧
      Equivalent one one ε Ω 1 exchange ∧ ¬ Literal one one ε Ω 1 exchange := by
  refine ⟨symmetry_admissible one one ε 1 (one_mem _) (by rw [Matrix.mul_one, Matrix.one_mul]),
    symmetry_admissible one one ε exchange exchange_unitary exchange_commutes, ?_, ?_,
    not_literal Ω⟩
  · rw [star_one, one_mulVec, exchange_star, exchange_keeps Ω h]
  · exact ⟨exchange, exchange_unitary, 1, one_mem _, 1, one_mem _, 1, exchange_commutes,
      by rw [one_kronecker_one], by simp, by rw [exchange_keeps Ω h, one_smul]⟩

#print axioms Literal
#print axioms literal_equivalent
#print axioms symmetry_admissible
#print axioms trade
#print axioms exchange
#print axioms trade_trade
#print axioms exchange_mul
#print axioms exchange_star
#print axioms exchange_unitary
#print axioms constraint_eq
#print axioms level
#print axioms exchange_commutes
#print axioms exchange_keeps
#print axioms not_literal
#print axioms amplitude
#print axioms equal
#print axioms differ
end Reading
