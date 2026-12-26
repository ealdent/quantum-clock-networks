import ClockFlow.Evolution

/-! One scalar certificate, uniform on operations in the entire band,
with no regularity or commutativity assumption across sites. -/
noncomputable section
namespace ClockFlow.Fine
open Real Finset
variable {P : Type*} [Fintype P] {p H Z : P → ℝ} {r : ℝ}

def signal (p H Z : P → ℝ) := ∑ i, p i * excess (H i) (Z i)
def scatter (p H Z : P → ℝ) := ∑ i, p i * distance2 (H i) (Z i)
def resolution (p Z : P → ℝ) := ∑ i, p i * Z i^2
def score (p H Z : P → ℝ) := 3*signal p H Z + 2*resolution p Z

theorem certificate (a : ∀ i, 0 < p i) (b : ∀ i, 0 < Z i)
    (g : ∀ i, load2 (H i) (Z i) ≤ 1) :
    0 ≤ signal p H Z ∧ scatter p H Z ≤ score p H Z ∧
    signal p H Z ≤ 6 * scatter p H Z ∧
    (signal p H Z = 0 ↔ ∀ i, H i = 0) := by
  have nn (i : P) := (slope_sign (b i) (g i)).1
  have pos (i : P) (_ : i ∈ univ) := mul_nonneg (a i).le (nn i)
  refine ⟨sum_nonneg pos,?_,?_,?_⟩
  · unfold scatter score signal resolution
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have d := endpoint_bound (b i) (g i)
    have v : Z i^2 ≤ 1 := by
      have e := g i
      unfold load2 at e
      linarith [sq_nonneg (H i)]
    have u := mul_le_mul_of_nonneg_right v (nn i)
    linarith [mul_le_mul_of_nonneg_left d (a i).le,mul_le_mul_of_nonneg_left u (a i).le]
  · unfold signal scatter
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    linarith [mul_le_mul_of_nonneg_left (slope_converse (b i) (g i)) (a i).le]
  unfold signal
  rw [sum_eq_zero_iff_of_nonneg pos]
  simp only [mem_univ,true_implies,mul_eq_zero,fun i => (a i).ne',false_or,
    fun i => (slope_sign (b i) (g i)).2]

theorem cauchy (a : ∀ i, 0 < p i) (norm : ∑ i, p i = 1) (f : P → ℝ) :
    (∑ i, p i * f i) ≤ √(∑ i, p i * (f i)^2) := by
  let m := ∑ i, p i * f i
  have s := sum_nonneg (s := univ) (fun i _ => mul_nonneg (a i).le (sq_nonneg (f i-m)))
  have e (i : P) : p i * (f i-m)^2 = p i * (f i)^2 - 2*m*(p i*f i) + m^2*p i := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,norm,mul_one] at s
  apply le_sqrt_of_sq_le
  unfold m at s
  linarith

def bound (p H Z : P → ℝ) (r : ℝ) := 2*r*√(score p H Z) + 4*r*√(resolution p Z)

theorem total (a : ∀ i, 0 < p i) (norm : ∑ i, p i = 1)
    (pr : 0 < r) (b : ∀ i, 0 < Z i) (e : ∀ i, Z i = r*p i)
    (g : ∀ i, load2 (H i) (Z i) ≤ 1) :
    ∑ i, charge (H i) (Z i) ≤ bound p H Z r := by
  have j := cauchy a norm (fun i => error (H i) (Z i))
  simp only [error_sq] at j
  have j' := j.trans (sqrt_le_sqrt (certificate a b g).2.1)
  have m := cauchy a norm Z
  have v (i : P) : charge (H i) (Z i) =
      2*r * (p i * error (H i) (Z i)) + 4*r * (p i * Z i) := by
    rw [charge,e i]
    ring
  simp only [v,sum_add_distrib,← mul_sum,bound]
  exact add_le_add (mul_le_mul_of_nonneg_left j' (by positivity))
    (mul_le_mul_of_nonneg_left m (by positivity))

theorem sublist_charge (b : ∀ i, 0 < Z i) (H : P → ℝ) {l : List P} (nd : l.Nodup) :
    (l.map (fun i => charge (H i) (Z i))).sum ≤ ∑ i, charge (H i) (Z i) := by
  classical
  rw [← List.sum_toFinset _ nd]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro i _ _
  have := b i
  unfold charge error
  positivity

theorem all_words {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {F : P → G →ₗ[ℂ] G} {V : P → G ≃ₗᵢ[ℂ] G}
    (a : ∀ i, 0 < p i) (norm : ∑ i, p i = 1)
    (pr : 0 < r) (b : ∀ i, 0 < Z i) (e : ∀ i, Z i = r*p i)
    (s : (∑ i, demand (H i) (Z i)) ≤ π/2)
    (f : ∀ i, 2*Z i ≤ 1) (t : ∀ i, (F i).IsSymmetric) (c : ∀ i, small (F i))
    (gate : ∀ i, Gate (F i) (H i) (Z i) (V i))
    (l : List P) (nd : l.Nodup) (u : G) :
    ‖run (fun i => ⇑(V i)) l u - run (ideal t Z) l u‖ ≤ bound p H Z r * ‖u‖ := by
  have g := joint_guard b s
  have x := product_error t c b g f gate l u u
  rw [sub_self,norm_zero,zero_add] at x
  exact x.trans (mul_le_mul_of_nonneg_right ((sublist_charge b H nd).trans
    (total a norm pr b e g)) (norm_nonneg _))

end ClockFlow.Fine
