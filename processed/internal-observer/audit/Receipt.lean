import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open scoped InnerProductSpace
namespace Receipt

/- Templated amplitudes at the two ends of a reversible link.
   The third argument is the real cross term for its unitary. -/
theorem overlap (a b x c : ℝ)
    (unit : a^2+b^2=1) (nn : 0 ≤ c) (cross : x ≤ c*a*b) :
    (a^2+b^2+2*x)/2 ≤ (1+c)/2 := by
  nlinarith [mul_nonneg nn (sq_nonneg (a-b))]

variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℝ M]

/-- Weighted sum of two projections. A high-eigenvalue vector must
    give an eigenvector of the doubly compressed projection. -/
theorem compress (P Q : M →ₗ[ℝ] M) (v : M)
    (pp : P (P v) = P v) (qq : Q (Q v) = Q v)
    (μ k t : ℝ) (eig : μ • P v + k • Q v = t • v) :
    ((t-μ)*(t-k)) • P v = (μ*k) • P (Q (P v)) := by
  have eqP := congrArg P eig
  have eqQ := congrArg Q eig
  simp only [map_add, map_smul, pp, qq] at eqP eqQ
  have a : (t-μ) • P v = k • P (Q v) := by
    rw [sub_smul, ← eqP, add_sub_cancel_left]
  have b : (t-k) • Q v = μ • Q (P v) := by
    rw [sub_smul, ← eqQ, add_sub_cancel_right]
  have h := congrArg P b
  simp only [map_smul] at h
  rw [mul_comm (t-μ), mul_smul, a, smul_comm (t-k), h, mul_comm μ, mul_smul]

theorem polynomial (P Q : M →ₗ[ℝ] M) (v : M)
    (pp : P (P v) = P v) (qq : Q (Q v) = Q v)
    (μ k t c : ℝ) (eig : μ • P v + k • Q v = t • v)
    (h : 0 < ⟪P v, P v⟫_ℝ)
    (hk : 0 ≤ μ*k)
    (bound : ⟪P (Q (P v)), P v⟫_ℝ ≤ (1+c)/2*⟪P v, P v⟫_ℝ) :
    (t-μ)*(t-k) ≤ μ*k*((1+c)/2) := by
  apply le_of_mul_le_mul_right _ h
  have a := congrArg (fun x => ⟪x, P v⟫_ℝ) (compress P Q v pp qq μ k t eig)
  simp only [real_inner_smul_left] at a
  rw [a, mul_assoc (μ*k)]
  exact mul_le_mul_of_nonneg_left bound hk

def floorCost (μ k c : ℝ) : ℝ := (μ+k - Real.sqrt (μ^2+k^2+2*μ*k*c))/2

theorem floorBound (μ k t c : ℝ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 ≤ c)
    (h : (t-μ)*(t-k) ≤ μ*k*((1+c)/2)) :
    floorCost μ k c ≤ μ+k-t := by
  unfold floorCost
  have g := Real.sq_sqrt (show 0 ≤ μ^2+k^2+2*μ*k*c by positivity)
  have p := Real.sqrt_nonneg (μ^2+k^2+2*μ*k*c)
  by_contra! bad
  have q : Real.sqrt (μ^2+k^2+2*μ*k*c) < 2*t-μ-k := by linarith
  have big := mul_pos (sub_pos.mpr q)
    (show 0 < 2*t-μ-k+Real.sqrt (μ^2+k^2+2*μ*k*c) by linarith)
  nlinarith only [g,h,big]

theorem certify (μ k t c d : ℝ) (hμ : 0 < μ) (hk : 0 < k)
    (h : (t-μ)*(t-k) ≤ μ*k*((1+c)/2)) (cost : d=μ+k-t) :
    2*(μ-d)*(k-d)/(μ*k)-1 ≤ c := by
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), cost]
  nlinarith

theorem separation (μ k c : ℝ)
    (hμ : 0 < μ) (hk : 0 < k) (hc : 0 ≤ c) (lt : c < 1) :
    0 < floorCost μ k c := by
  have u : μ^2+k^2+2*μ*k*c < (μ+k)^2 := by
    nlinarith [mul_pos (mul_pos hμ hk) (sub_pos.mpr lt)]
  have g := Real.sq_sqrt (show 0 ≤ μ^2+k^2+2*μ*k*c by positivity)
  unfold floorCost
  by_contra! bad
  have a : μ+k ≤ Real.sqrt (μ^2+k^2+2*μ*k*c) := by linarith
  nlinarith only [g,u,pow_le_pow_left₀ (show 0 ≤ μ+k by positivity) a 2]

theorem pauli : floorCost 3 4 0 = 1 := by
  have a : (3:ℝ)^2+4^2+2*3*4*0 = 5^2 := by norm_num
  unfold floorCost
  rw [a,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5)]
  norm_num

/-- Block determinant for a single faulty calibration. Its lowest
    eigenvalue is half the sum minus half the gap. -/
theorem block (k γ u v E : ℝ) :
    (k/2 + γ*u - E)*(k/2 + γ*v - E) - (k/2)^2 =
    ((k+γ*(u+v)-2*E)^2 - k^2 - γ^2*(u-v)^2)/4 := by ring

def A (t : ℝ) := 1+t^4
def B (t : ℝ) := t+t^6
def C (t : ℝ) := t^3 * A t
def Z (t : ℝ) := A t + 6*B t + 9*C t
def right (t : ℝ) := A t + 3*C t
def wrong (t : ℝ) := 2*B t + 2*C t
def score (t : ℝ) := (right t+3*t^2*wrong t)/(Z t*(1+3*t^2))

theorem counts (t : ℝ) : right t + 3*wrong t = Z t := by
  unfold right wrong Z
  ring

theorem contrast (t : ℝ) :
    right t - wrong t = (1-t)^4*(1+2*t+2*t^2+t^3) := by
  unfold right wrong C B A
  ring

theorem aboveChance (t : ℝ) (ht : 0 < t) (lo : t < 1) :
    1/4 < score t := by
  have positive : 0 < right t - wrong t := by
    rw [contrast]
    have g := sub_pos.mpr lo
    positivity
  have positive' : 0 < (1-t^2)*(right t - wrong t) :=
    mul_pos (by nlinarith) positive
  have z : 0 < Z t := by unfold Z C B A; positivity
  unfold score
  rw [lt_div_iff₀ (by positivity), ← counts]
  nlinarith only [positive']

theorem exampleScore :
    score (1/64) = 18015018159190406/19718299464275099 ∧
    0.91361 < score (1/64) ∧ score (1/64) < 0.91362 := by
  unfold score Z right wrong C B A
  norm_num

/-- Unique-ground obstruction for coherent, independently verifiable
    records. G commutes with sign A, K with sign B, and J is the
    remaining contact. The hypotheses are the variational gap bounds
    for A and B, span bound for AB and norm estimates for J. -/
theorem blindContact {R : Type} [Ring R]
    (A B G K J : R) (e : R →+ ℝ)
    (ha : A*A = 1) (hb : B*B = 1) (ab : A*B = B*A)
    (ag : A*G = G*A) (bk : B*K = K*B)
    (δ Δ L x y ε : ℝ)
    (j₁ : e (A*J*A) ≤ δ) (j₂ : e (B*J*B) ≤ δ)
    (j₃ : -δ ≤ e (A*B*J*(B*A))) (j₄ : -δ ≤ e J)
    (ground : e (G+K+J) = 0)
    (ga : Δ*(1-x^2) ≤ e (A*(G+K+J)*A))
    (gb : Δ*(1-y^2) ≤ e (B*(G+K+J)*B))
    (span : e (A*B*(G+K+J)*(B*A)) ≤ L*(1-(1-2*ε)^2)) :
    Δ*((1-x^2)+(1-y^2)) ≤ 4*L*ε*(1-ε)+4*δ := by
  have g : A*G*A = G := by rw [ag, mul_assoc, ha, mul_one]
  have k : B*K*B = K := by rw [bk, mul_assoc, hb, mul_one]
  have bothG : A*B*G*(B*A) = B*G*B := by
    rw [ab, mul_assoc B A G, ← ab, ← mul_assoc _ A B, mul_assoc B (A*G), g]
  have bothK : A*B*K*(B*A) = A*K*A := by
    rw [mul_assoc A B K, ← mul_assoc _ B A, mul_assoc A (B*K), k]
  simp only [mul_add, add_mul, map_add, bothG, bothK, g, k] at ground ga gb span
  linarith

/-- If the correct sector outweighs each wrong sector by at most
    factor r, this is the sharp success ceiling. -/
theorem staticBound (x y z w r : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (hr : 0 < r)
    (hy' : x ≤ r*y) (hz' : x ≤ r*z) (hw' : x ≤ r*w) :
    x/(x+y+z+w) ≤ r/(r+3) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- A sum over arbitrary (possibly degenerate) energy labels. -/
theorem risk {ι : Type} (S : Finset ι) (w cost bad : ι → ℝ)
    (gap : ℝ) (hp : 0 < gap) (hw : ∀ i ∈ S, 0 ≤ w i)
    (h : ∀ i ∈ S, bad i * gap ≤ cost i) :
    (∑ i ∈ S, w i * bad i) ≤ (∑ i ∈ S, w i * cost i)/gap := by
  rw [le_div_iff₀ hp, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

section Static

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

/-- View the two templates as coefficient matrices with carrier rows
    and reference columns. A full-rank template distinguishes even
    arbitrary linear links, up to a nonzero scalar. A unitary link
    and a unitary target then agree up to phase. -/
theorem exactReceipt (L C W V : Mat) (full : L * C = 1) :
    (∃ x y : ℂ, x ≠ 0 ∧ y ≠ 0 ∧ V * (x • L) = y • (W * L)) ↔
    (∃ z : ℂ, z ≠ 0 ∧ V = z • W) := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    have eq := congrArg (fun m : Mat => m * C) h
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, full, mul_one] at eq
    refine ⟨x⁻¹ * y, mul_ne_zero (inv_ne_zero hx) hy, ?_⟩
    rw [MulAction.mul_smul, ← eq, inv_smul_smul₀ hx]
  · rintro ⟨z,hz,rfl⟩
    refine ⟨1,z,one_ne_zero,hz,?_⟩
    rw [one_smul, smul_mul_assoc]

/-- The coefficient matrix of an exactly calibrated template has
    maximally mixed carrier marginal. This determines its overlap
    with every possible link, including entangling ones. -/
theorem templateTrace (L R W V : Mat) (r : R = W * L)
    (full : L * Lᴴ = (1/4:ℂ) • (1:Mat)) :
    trace (Rᴴ * (V * L)) = (1/4:ℂ) * trace (Wᴴ * V) := by
  rw [r, conjTranspose_mul, ← mul_assoc, mul_assoc Lᴴ, trace_mul_cycle, ← mul_assoc,
    full, smul_mul_assoc, one_mul, smul_mul_assoc, trace_smul, smul_eq_mul]

/-- On a finite spectrum, every scalar function of a Hermitian law
    has such a polynomial representation, by interpolation. -/
theorem preservesPolynomial (H U : Mat) (h : U * H = H * U)
    (N : ℕ) (c : ℕ → ℂ) :
    U * (∑ i ∈ Finset.range N, c i • H^i) =
      (∑ i ∈ Finset.range N, c i • H^i) * U := by
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have eq : U * H^i = H^i * U := (show Commute U H from h).pow_right i
  rw [mul_smul_comm, smul_mul_assoc, eq]

/-- Reversible sector shifts preserving a state preserve the report
    weight, including in a state with noncommuting spin interactions. -/
theorem shift (ρ A B U V : Mat) (inv : U * V = 1)
    (symm : U * ρ = ρ * U) (step : U * A = B * U)
    (inv' : V * U = 1) :
    trace (ρ * A) = trace (ρ * B) := by
  calc
    _ = trace (V * U * (ρ * A)) := by rw [inv', one_mul]
    _ = trace ((U * (ρ * A)) * V) := by rw [mul_assoc, trace_mul_comm V]
    _ = trace (ρ * B) := by
      rw [← mul_assoc U, symm, mul_assoc ρ, step, ← mul_assoc, mul_assoc, inv, mul_one]

theorem unbiased (ρ A B C D : Mat) (complete : A+B+C+D = 1)
    (trans : ∀ T : Mat, T = B ∨ T = C ∨ T = D →
      ∃ U V : Mat, U * V = 1 ∧ U * ρ = ρ * U ∧ U * A = T * U ∧ V * U = 1) :
    4 * trace (ρ * A) = trace ρ := by
  have eq (T : Mat) (ht : T = B ∨ T = C ∨ T = D) : trace (ρ * A) = trace (ρ * T) := by
    obtain ⟨U,V,i,s,u,j⟩ := trans T ht
    exact shift ρ A T U V i s u j
  have h : trace (ρ * (A+B+C+D)) = trace ρ := by rw [complete, mul_one]
  simp only [mul_add, trace_add, ← eq B (Or.inl rfl), ← eq C (Or.inr (Or.inl rfl)),
    ← eq D (Or.inr (Or.inr rfl))] at h
  rw [← h]
  ring
end Static

#print axioms exactReceipt
#print axioms templateTrace
#print axioms preservesPolynomial
#print axioms shift
#print axioms unbiased
#print axioms staticBound
#print axioms risk
#print axioms overlap
#print axioms compress
#print axioms polynomial
#print axioms floorBound
#print axioms certify
#print axioms separation
#print axioms pauli
#print axioms block
#print axioms counts
#print axioms contrast
#print axioms aboveChance
#print axioms exampleScore
#print axioms blindContact
end Receipt
