import ModularTime.AreaClockCapacity

/-! Finite spectral trace and extension. Real and imaginary parts may be
included as distinct indices, with the same occupation. Normalizing
with a vacuum component leaves the link bound intact. -/
noncomputable section
namespace ModularTime.Gowdy.ClockGraph
open Finset Real Set ClockTrace
set_option maxHeartbeats 1100000

variable {V H I : Type*} [Fintype V] [Fintype H] [Fintype I] (G : Network V H)
variable {a b : I → ℝ}

theorem trace (r : V) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (x : I → V → ℝ)
    (h1 : ∑ i, a i * mass G (x i) ≤ 1) (h2 : ∑ i, b i * motion G (x i) ≤ 1) :
    ∑ i, price G r (a i) (b i) * (x i r)^2 ≤ 2 := by
  have h := sum_le_sum (s:=univ) (fun i _ => point G r (ha i) (hb i) (x i))
  unfold form at h
  rw [sum_add_distrib] at h
  exact h.trans ((add_le_add h1 h2).trans (by norm_num))

def continuation (r : V) (a b x : I → ℝ) (i : I) (v : V) :=
  x i * peak G r (a i) (b i) v

omit [Fintype I] in
theorem at_peak (r : V) (a b x : I → ℝ) (i : I) :
    continuation G r a b x i r = x i := by
  have h : peak G r (a i) (b i) r = 1 := (peak_mem G r (a i) (b i)).2
  rw [continuation,h,mul_one]

theorem contracts (r : V) (a b x : I → ℝ) (hx : ∑ i, (x i)^2 = 1) (v : V) :
    ∑ i, (continuation G r a b x i v)^2 ≤ 1 := by
  refine le_trans (b:=∑ i, (x i)^2) ?_ hx.le
  apply sum_le_sum
  intro i _
  have h := (peak_mem G r (a i) (b i)).1
  rw [continuation,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (h.1 v) (h.2 v))

theorem scale (a b c : ℝ) (f : V → ℝ) :
    form G a b (fun v => c*f v) = form G a b f * c^2 := by
  have h1 : mass G (fun v => c*f v) = mass G f * c^2 := by
    unfold mass
    rw [sum_mul]
    exact sum_congr rfl (fun i _ => by ring)
  have h2 : motion G (fun v => c*f v) = motion G f * c^2 := by
    unfold motion
    rw [sum_mul]
    exact sum_congr rfl (fun i _ => by ring)
  rw [form,h1,h2,form]
  ring

theorem extend (r : V) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (x : I → ℝ)
    (h : ∑ i, price G r (a i) (b i) * (x i)^2 ≤ 1) :
    let z := continuation G r a b x
    (∑ i, a i * mass G (z i)) ≤ 1 ∧ (∑ i, b i * motion G (z i)) ≤ 1 := by
  intro z
  have he (i : I) : form G (a i) (b i) (z i) = price G r (a i) (b i) * (x i)^2 :=
    scale G (a i) (b i) (x i) (peak G r (a i) (b i))
  constructor
  · apply le_trans _ h
    exact sum_le_sum (fun i _ => (le_add_of_nonneg_right
      (mul_nonneg (hb i) (motion_nonneg G (z i)))).trans_eq (he i))
  · apply le_trans _ h
    exact sum_le_sum (fun i _ => (le_add_of_nonneg_left
      (mul_nonneg (ha i) (mass_nonneg G (z i)))).trans_eq (he i))

theorem fill_sq (x : I → ℝ) (hx : ∑ i, (x i)^2 ≤ 1) :
    filler x ^ 2 = 1 - (∑ i, (x i)^2) / 2 := Real.sq_sqrt (by linarith)

theorem fill_step (x y : I → ℝ) (hx : ∑ i, (x i)^2 ≤ 1) (hy : ∑ i, (y i)^2 ≤ 1) :
    (filler x-filler y)^2 ≤ (∑ i, (x i-y i)^2)/2 := by
  have h1 : (∑ i, (x i+y i)^2) ≤ 4 := by
    calc
      _ ≤ ∑ i, (2*(x i)^2+2*(y i)^2) :=
        sum_le_sum (fun i _ => by linarith only [sq_nonneg (x i-y i)])
      _ ≤ 4 := by rw [sum_add_distrib,← mul_sum,← mul_sum]; linarith
  have h0 : 0 ≤ ∑ i, (x i-y i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have h2 := (sum_mul_sq_le_sq_mul_sq univ (fun i => x i-y i)
    (fun i => x i+y i)).trans (mul_le_mul_of_nonneg_left h1 h0)
  have h3 : ∑ i, (x i-y i)*(x i+y i) = -2*((filler x)^2-(filler y)^2) := by
    simp_rw [show ∀ i, (x i-y i)*(x i+y i) = (x i)^2-(y i)^2 from fun _ => by ring]
    rw [sum_sub_distrib,fill_sq x hx,fill_sq y hy]
    ring
  rw [h3] at h2
  have h4 : 2 ≤ (filler x+filler y)^2 := by
    have h5 : √((1:ℝ)/2) ≤ filler x := Real.sqrt_le_sqrt (by linarith)
    have h6 : √((1:ℝ)/2) ≤ filler y := Real.sqrt_le_sqrt (by linarith)
    have h7 := pow_le_pow_left₀ (by positivity : 0 ≤ √((1:ℝ)/2) + √((1:ℝ)/2))
      (add_le_add h5 h6) 2
    linarith only [h7,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [h2,mul_le_mul_of_nonneg_right h4 (sq_nonneg (filler x-filler y))]

theorem link_bound (x y w : I → ℝ) (hx : ∑ i, (x i)^2 ≤ 1) (hy : ∑ i, (y i)^2 ≤ 1)
    (hw : ∀ i, 1 ≤ w i) :
    (∑ i, w i*(x i/√2-y i/√2)^2) + (filler x-filler y)^2 ≤ ∑ i, w i*(x i-y i)^2 := by
  have h : (∑ i, (x i-y i)^2) ≤ ∑ i, w i*(x i-y i)^2 :=
    sum_le_sum (fun i _ => le_mul_of_one_le_left (sq_nonneg _) (hw i))
  simp only [← sub_div,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    ← mul_div_assoc,← sum_div]
  linarith only [h,fill_step x y hx hy]

end ModularTime.Gowdy.ClockGraph
