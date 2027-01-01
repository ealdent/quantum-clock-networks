import ModularTime.AreaClockPath

/-! Trial profiles for an endpoint of the uniform path. The first
gives a mesh-independent bound using a geometric series. The second
gives a strict loss at every bounded link penalty. -/
noncomputable section
namespace ModularTime.Gowdy.ClockGraph.Path
open Finset Real
set_option maxHeartbeats 1200000

variable {n : ℕ} {x t b : ℝ}

def energy (x : ℝ) (n : ℕ) (f : ℕ → ℝ) :=
  (∑ i ∈ range (n+1), (f i)^2) + x * ∑ i ∈ range n, (f (i+1)-f i)^2

theorem geometric (hx : 0 ≤ x) (n : ℕ) :
    let q := √x/(1+√x)
    energy x n (fun i => q^i) ≤ 1+√x := by
  intro q
  have hstep : q^2*(1+√x) + x*(q-1)^2 ≤ √x := by
    have h0 : 0 < 1+√x := by positivity
    have h : q^2*(1+√x) + x*(q-1)^2 = √x - √x/(1+√x)^2 := by
      unfold q
      field_simp
      linarith only [Real.sq_sqrt hx,congrArg (√x * ·) (Real.sq_sqrt hx)]
    rw [h]
    exact sub_le_self _ (by positivity)
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    have h1 : energy x (n+1) (fun i => q^i) =
        q^2*energy x n (fun i => q^i) + 1+x*(q-1)^2 := by
      unfold energy
      rw [sum_range_succ' (fun i => (q^i)^2),
        sum_range_succ' (fun i => (q^(i+1)-q^i)^2)]
      simp only [pow_zero,Nat.zero_add,pow_succ q]
      have e1 (i : ℕ) : (q^i*q)^2 = q^2*(q^i)^2 := by ring
      have e2 (i : ℕ) : (q^i*q*q-q^i*q)^2 = q^2*(q^i*q-q^i)^2 := by ring
      simp_rw [e1,e2,← mul_sum]
      ring
    rw [h1]
    linarith only [hstep,mul_le_mul_of_nonneg_left ih (sq_nonneg q)]

theorem witness (hb : 0 ≤ b) (n : ℕ) :
    ∃ f : ℕ → ℝ, f 0 = 1 ∧
      average n f + b*variation n f ≤ 1/(n+1:ℝ)+√b := by
  let x := b*n*(n+1:ℝ)
  let q := √x/(1+√x)
  have hx : 0 ≤ x := by unfold x; positivity
  refine ⟨fun i => q^i, pow_zero _,?_⟩
  have hs : √x ≤ √b*(n+1:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hb]
    unfold x
    exact ⟨by positivity,by nlinarith [mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) n)]⟩
  have hh : energy x n (fun i => q^i) ≤ 1+√x := geometric hx n
  unfold average variation
  have hn : 0 < (n:ℝ)+1 := by positivity
  unfold energy x at hh
  field_simp
  linarith only [hs,hh]

theorem id_sum (n : ℕ) :
    (∑ i ∈ range (n+1), (i:ℝ)) = n*(n+1:ℝ)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

def ramp (n : ℕ) (t : ℝ) (i : ℕ) := 1-t*((i:ℝ)/n)

theorem tilt_witness (hn : 1 ≤ n) (t : ℝ) :
    ramp n t 0 = 1 ∧ average n (ramp n t) ≤ 1-t+t^2 ∧ variation n (ramp n t) = t^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨by simp [ramp],?_,?_⟩
  · have h : ∀ i ∈ range (n+1), (ramp n t i)^2 ≤ (1+t^2) - (2*t/n)*(i:ℝ) := by
      intro i hi
      have h1 : (i:ℝ)/n ≤ 1 :=
        (div_le_one hp).mpr (by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hi)))
      have h2 := pow_le_one₀ (by positivity : (0:ℝ) ≤ (i:ℝ)/n) h1 (n:=2)
      unfold ramp
      rw [show (2*t/n)*(i:ℝ) = 2*t*((i:ℝ)/n) by ring]
      linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]
    unfold average
    apply (div_le_div_of_nonneg_right (sum_le_sum h) (by positivity : 0 ≤ (n:ℝ)+1)).trans
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,id_sum]
    push_cast
    exact le_of_eq (by field_simp; ring)
  · have h (i : ℕ) : (ramp n t (i+1)-ramp n t i)^2 = (t/n)^2 := by
      unfold ramp
      push_cast
      ring
    simp only [variation,h,sum_const,card_range,nsmul_eq_mul]
    field_simp

end ModularTime.Gowdy.ClockGraph.Path
