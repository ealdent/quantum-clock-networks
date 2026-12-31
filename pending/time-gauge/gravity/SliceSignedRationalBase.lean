import SliceSignedMoment
import SliceEndpointUniformBase

/-! # Rational coefficients on a compact parameter family -/
noncomputable section
namespace ADM.Slice.Signed
open Filter Set Endpoint
open scoped Topology
set_option maxHeartbeats 700000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  {m : Mean Ω} {a b h : C(Ω,ℝ)}

def linearCoeff (a b : C(Ω,ℝ)) (n : ℕ) : C(Ω,ℝ) :=
  ∑ k ∈ Finset.range (n+1), a^k*b^(n-k)

def squareCoeff (a b : C(Ω,ℝ)) (n : ℕ) : C(Ω,ℝ) :=
  ∑ k ∈ Finset.range (n+1), linearCoeff a b k * linearCoeff a b (n-k)

/-- Multiply the generating series by t without adding a constant term. -/
def delay {V : Type} [Zero V] (f : ℕ → V) : ℕ → V
  | 0 => 0
  | n+1 => f n

def numeratorCoeff (a b U V W : C(Ω,ℝ)) (n : ℕ) : C(Ω,ℝ) :=
  U*linearCoeff a b n + V*delay (linearCoeff a b) n +
    W*delay (delay (linearCoeff a b)) n

def J (m : Mean Ω) (a b h : C(Ω,ℝ)) (n : ℕ) : ℝ := m.avg (h*squareCoeff a b n)

def H (m : Mean Ω) (a b U V W : C(Ω,ℝ)) (n : ℕ) : ℝ :=
  m.avg (numeratorCoeff a b U V W n)

omit [CompactSpace Ω] in
theorem numeratorCoeff_add_two (a b U V W : C(Ω,ℝ)) (n : ℕ) :
    numeratorCoeff a b U V W (n+2) =
      U*linearCoeff a b (n+2) + V*linearCoeff a b (n+1) + W*linearCoeff a b n := rfl

namespace Rational
def lin (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), a^k*b^(n-k)

def sq (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), lin a b k * lin a b (n-k)

variable {x y : ℝ}

theorem lin_comm (x y : ℝ) (n : ℕ) : lin x y n = lin y x n := by
  simpa only [lin,Nat.add_sub_cancel] using geom_sum₂_comm x y (n+1)

theorem lin_exact (hl : y < x) (n : ℕ) :
    lin x y n = x/(x-y)*x^n - y/(x-y)*y^n := by
  have hn := (sub_pos.mpr hl).ne'
  have he : lin x y n * (x-y) = x^(n+1)-y^(n+1) := by
    simpa only [lin,Nat.add_sub_cancel] using geom_sum₂_mul x y (n+1)
  rw [pow_succ,pow_succ] at he
  field_simp
  nlinarith only [he]

theorem lin_lower (hb : 0 < y) (hl : y < x) (n : ℕ) : x^n ≤ lin x y n := by
  have hx := hb.trans hl
  have hs : ∀ k ∈ Finset.range (n+1), 0 ≤ x^k * y^(n-k) :=
    fun _ _ => by positivity
  simpa using Finset.single_le_sum hs (Finset.mem_range.mpr (Nat.lt_succ_self n))

theorem lin_pos (hb : 0 < y) (hl : y < x) (n : ℕ) : 0 < lin x y n :=
  (pow_pos (hb.trans hl) _).trans_le (lin_lower hb hl n)

theorem lin_upper (hb : 0 < y) (hl : y < x) (n : ℕ) :
    lin x y n ≤ x/(x-y)*x^n := by
  rw [lin_exact hl]
  exact sub_le_self _ (mul_nonneg (div_nonneg hb.le (sub_pos.mpr hl).le) (pow_nonneg hb.le _))

theorem lin_error (hb : 0 < y) (hl : y < x) (n : ℕ) :
    x/(x-y)*x^n - lin x y n ≤ x/(x-y)*y^n := by
  rw [lin_exact hl,sub_sub_cancel]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl.le
    (sub_pos.mpr hl).le) (pow_nonneg hb.le _)
end Rational

omit [CompactSpace Ω] in
theorem linearCoeff_apply (a b : C(Ω,ℝ)) (n : ℕ) (ξ : Ω) :
    linearCoeff a b n ξ = Rational.lin (a ξ) (b ξ) n := by
  simp only [linearCoeff,Rational.lin,ContinuousMap.sum_apply,ContinuousMap.mul_apply,
    ContinuousMap.pow_apply]

omit [CompactSpace Ω] in
theorem squareCoeff_apply (a b : C(Ω,ℝ)) (n : ℕ) (ξ : Ω) :
    squareCoeff a b n ξ = Rational.sq (a ξ) (b ξ) n := by
  simp only [squareCoeff,Rational.sq,ContinuousMap.sum_apply,ContinuousMap.mul_apply,
    linearCoeff_apply]

/-- Continuous coefficients of the two partial fractions of 1/Q. -/
def leading (hl : ∀ ξ, b ξ < a ξ) : C(Ω,ℝ) :=
  ⟨fun ξ => a ξ / (a ξ-b ξ),
    a.continuous.div (a.continuous.sub b.continuous) (fun ξ => (sub_pos.mpr (hl ξ)).ne')⟩

def trailing (hl : ∀ ξ, b ξ < a ξ) : C(Ω,ℝ) :=
  ⟨fun ξ => b ξ / (a ξ-b ξ),
    b.continuous.div (a.continuous.sub b.continuous) (fun ξ => (sub_pos.mpr (hl ξ)).ne')⟩

omit [CompactSpace Ω] in
theorem linearCoeff_exact (hl : ∀ ξ, b ξ < a ξ) (n : ℕ) :
    linearCoeff a b n = leading hl * a^n - trailing hl * b^n := by
  ext ξ
  simp only [linearCoeff_apply,ContinuousMap.sub_apply,ContinuousMap.mul_apply,
    ContinuousMap.pow_apply]
  exact Rational.lin_exact (hl ξ) n

#print axioms Rational.lin_exact
#print axioms Rational.lin_lower
#print axioms linearCoeff_exact
end ADM.Slice.Signed
