import ModularTime.AreaClockNetwork

/-! Comparing the scalar variational costs. In particular, a price
close to its constant-profile value stays close if the motion penalty
is reduced by a fixed positive factor. -/
noncomputable section
namespace ModularTime.Gowdy.ClockGraph
open Finset Real Set
set_option maxHeartbeats 1200000

variable {V H I : Type*} [Fintype V] [Fintype H] (G : Network V H)
variable {a b c d t β : ℝ}

theorem compare (r : V) (ht : 0 ≤ t) (ha : t*a ≤ c) (hb : t*b ≤ d) :
    t*price G r a b ≤ price G r c d := by
  let f := peak G r c d
  have h := mul_le_mul_of_nonneg_left (price_le G r a b (peak_mem G r c d)) ht
  change _ ≤ t*form G a b f at h
  apply h.trans
  change _ ≤ form G c d f
  rw [form,form,mul_add,← mul_assoc,← mul_assoc t b]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (mass_nonneg G f))
    (mul_le_mul_of_nonneg_right hb (motion_nonneg G f))

theorem scalar (r : V) (a b : ℝ) (ht : 0 ≤ t) :
    price G r (t*a) (t*b) = t*price G r a b := by
  apply le_antisymm _ (compare G r ht le_rfl le_rfl)
  have h := price_le G r (t*a) (t*b) (peak_mem G r a b)
  rw [form,mul_assoc,mul_assoc t b,← mul_add] at h
  exact h

theorem mean_price [Fintype I] (r : V) (x u v : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hu : ∑ i, x i*u i ≤ a) (hv : ∑ i, x i*v i ≤ b) :
    ∑ i, x i * price G r (u i) (v i) ≤ price G r a b := by
  let f := peak G r a b
  calc
    _ ≤ ∑ i, x i * form G (u i) (v i) f := sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (price_le G r _ _ (peak_mem G r a b)) (hx i))
    _ = (∑ i, x i*u i)*mass G f + (∑ i, x i*v i)*motion G f := by
      simp only [form,mul_add,← mul_assoc,sum_add_distrib,sum_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hu (mass_nonneg G f))
      (mul_le_mul_of_nonneg_right hv (motion_nonneg G f))

def towards (t : ℝ) (f : V → ℝ) := fun i => 1+t*(f i-1)

omit [Fintype H] in
theorem mass_step (t : ℝ) (f : V → ℝ) :
    mass G (towards t f) = 1-t+t*mass G f-t*(1-t)*mass G (fun i => f i-1) := by
  have h : 1-t = ∑ i, G.prob i*(1-t) := by rw [← sum_mul,G.normalized,one_mul]
  nth_rw 1 [h]
  unfold mass towards
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by ring)

theorem motion_step (t : ℝ) (f : V → ℝ) :
    motion G (towards t f) = t^2*motion G f := by
  unfold motion towards
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

theorem shrink (r : V) (hb : 0 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t*(1-price G r 1 (t*b)) ≤ 1-price G r 1 b := by
  let f := peak G r 1 (t*b)
  have h : f r = 1 := (peak_mem G r 1 (t*b)).2
  have hh := clamp G r zero_le_one hb (towards t f) (by simp [towards,h])
  rw [form,mass_step,motion_step] at hh
  change t*(1-form G 1 (t*b) f) ≤ _
  rw [form]
  linarith only [hh,mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
    (mass_nonneg G (fun i => f i-1))]

theorem reduced (r : V) (hb : 0 ≤ b) (ht : 0 < t) (ht' : t ≤ 1)
    (hp : 1-β ≤ price G r 1 b) : 1-β/t ≤ price G r 1 (t*b) := by
  have h : 1-price G r 1 (t*b) ≤ β/t := by
    rw [le_div_iff₀ ht,mul_comm]
    linarith only [hp,shrink G r hb ht.le ht']
  linarith only [h]

theorem clipped [Fintype I] (r : V) (hb : 0 ≤ b) (ht : 0 < t) (ht' : t ≤ 1)
    (hp : 1-β ≤ price G r 1 b) (l u v : I → ℝ) (x : I → V → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hu : ∀ i, l i ≤ u i)
    {ε : ℝ} (he : 0 ≤ ε) (hv : ∀ i, l i * (t*b) ≤ ε*v i)
    (h1 : ∑ i, u i * mass G (x i) ≤ 1) (h2 : ∑ i, v i * motion G (x i) ≤ 1) :
    (1-β/t) * (∑ i, l i * (x i r)^2) ≤ 1+ε := by
  have hh (i : I) :
      (1-β/t)*(l i*(x i r)^2) ≤ u i*mass G (x i) + ε*(v i*motion G (x i)) := by
    have h0 := mul_le_mul_of_nonneg_right (reduced G r hb ht ht' hp) (sq_nonneg (x i r))
    have h3 := mul_le_mul_of_nonneg_left
      (h0.trans (point G r zero_le_one (mul_nonneg ht.le hb) (x i))) (hl i)
    rw [form,one_mul,mul_add,← mul_assoc (l i) (t*b),← mul_assoc (l i) (1-β/t),
      mul_comm (l i) (1-β/t),mul_assoc (1-β/t)] at h3
    rw [← mul_assoc ε]
    exact h3.trans (add_le_add (mul_le_mul_of_nonneg_right (hu i) (mass_nonneg G (x i)))
      (mul_le_mul_of_nonneg_right (hv i) (motion_nonneg G (x i))))
  have h := sum_le_sum (s:=univ) (fun i _ => hh i)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at h
  exact h.trans (add_le_add h1 (mul_le_of_le_one_right he h2))

end ModularTime.Gowdy.ClockGraph
