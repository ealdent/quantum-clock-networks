import ClockFlow.Products

/-! In a common input frame, projection onto the complete sector is
weighted averaging. Quantitative locality bound for an arbitrary branch
of an operation, including nonunitary and clock-mixing branches. -/
noncomputable section
namespace ClockFlow.Edit
open Finset

variable {V G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {p : V → ℝ} {s : Finset V} {x : V → G} {a b : G}

def mass (p : V → ℝ) (s : Finset V) := ∑ v ∈ s, p v

def weighted (p : V → ℝ) (s : Finset V) (x : V → G) := ∑ v ∈ s, p v • x v

def cost (p : V → ℝ) (s : Finset V) (x : V → G) (u : G) :=
  ∑ v ∈ s, p v * ‖x v - u‖^2

omit [InnerProductSpace ℝ G] in
theorem cost_nonneg (hp : ∀ v, 0 ≤ p v) (s : Finset V) (x : V → G) (u : G) :
    0 ≤ cost p s x u :=
  sum_nonneg fun v _ => mul_nonneg (hp v) (sq_nonneg _)

theorem expansion (p : V → ℝ) (s : Finset V) (x : V → G) (u : G) :
    cost p s x u = cost p s x 0 - 2 * inner ℝ (weighted p s x) u + mass p s * ‖u‖^2 := by
  simp only [cost,weighted,mass,sub_zero,sum_inner,real_inner_smul_left,mul_sum,sum_mul,
    ← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  rw [norm_sub_sq_real]
  ring

theorem split_cost (h : weighted p s x = mass p s • b) (a : G) :
    cost p s x a = cost p s x b + mass p s * ‖b-a‖^2 := by
  rw [expansion p s x a,expansion p s x b,h,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,norm_sub_sq_real]
  ring

variable [Fintype V]

theorem projection (norm : mass p univ = 1) (x : V → G) (a : G) :
    cost p univ x a = cost p univ x (weighted p univ x) + ‖weighted p univ x - a‖^2 := by
  simpa only [norm,one_mul] using split_cost
    (show weighted p univ x = mass p univ • weighted p univ x by rw [norm,one_smul]) a

variable [DecidableEq V]

omit [NormedAddCommGroup G] [InnerProductSpace ℝ G] in
theorem complement_mass (norm : mass p univ = 1) (s : Finset V) :
    mass p sᶜ = 1 - mass p s := by
  apply eq_sub_iff_add_eq.mpr
  exact (sum_compl_add_sum s p).trans norm

theorem limited (outside : ∀ v ∉ s, x v = a) :
    weighted p univ x = weighted p s x + mass p sᶜ • a ∧
    ∀ b, cost p univ x b = cost p s x b + mass p sᶜ * ‖a-b‖^2 := by
  constructor
  · unfold weighted mass
    rw [← sum_add_sum_compl s,sum_smul]
    congr 1
    apply sum_congr rfl
    intro v hv
    rw [outside v (mem_compl.mp hv)]
  intro b
  unfold cost mass
  rw [← sum_add_sum_compl s,sum_mul]
  congr 1
  apply sum_congr rfl
  intro v hv
  rw [outside v (mem_compl.mp hv)]

/-- A sharp Pythagorean identity. The branch has constant amplitude a
off the allowed set and conditional mean b on it. -/
theorem price (norm : mass p univ = 1) (outside : ∀ v ∉ s, x v = a)
    (avg : weighted p s x = mass p s • b) :
    weighted p univ x = a + mass p s • (b-a) ∧
    cost p univ x (weighted p univ x) =
      cost p s x b + (1 - mass p s) * mass p s * ‖b-a‖^2 := by
  obtain ⟨t,z⟩ := limited outside
  rw [avg,complement_mass norm] at t
  have e : weighted p univ x - a = mass p s • (b-a) := by rw [t]; module
  refine ⟨by rw [← e]; abel,?_⟩
  have k := projection norm x a
  rw [e,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,z a,sub_self,norm_zero,split_cost avg] at k
  linarith

theorem locality (hp : ∀ v, 0 ≤ p v) (norm : mass p univ = 1)
    (q : mass p s ≠ 0) (outside : ∀ v ∉ s, x v = a) :
    (1 - mass p s) * ‖weighted p univ x - a‖^2 ≤
      mass p s * cost p univ x (weighted p univ x) := by
  let b := (mass p s)⁻¹ • weighted p s x
  have avg : weighted p s x = mass p s • b := by
    unfold b
    rw [smul_smul,mul_inv_cancel₀ q,one_smul]
  obtain ⟨t,z⟩ := price norm outside avg
  have e : weighted p univ x - a = mass p s • (b-a) := by rw [t]; abel
  rw [e,z,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have nn : 0 ≤ mass p s := sum_nonneg fun v _ => hp v
  linarith [mul_nonneg nn (cost_nonneg hp s x b)]

omit [NormedAddCommGroup G] [InnerProductSpace ℝ G] [DecidableEq V] in
theorem exact_locality (outside : ∀ v ∉ s, x v = a) (proper : s ≠ univ)
    (sector : ∀ v, x v = b) : b = a := by
  have miss : ∃ v, v ∉ s := by
    by_contra! h
    exact proper (eq_univ_of_forall h)
  obtain ⟨v,hv⟩ := miss
  exact (sector v).symm.trans (outside v hv)

end ClockFlow.Edit
