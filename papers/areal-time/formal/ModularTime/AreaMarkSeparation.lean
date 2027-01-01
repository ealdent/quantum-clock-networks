import ModularTime.AreaMarkBudget

/-! A strict distinction between the squared ambiguity radius, the
per-label mean constraint and the population mean constraint. -/
noncomputable section
namespace ModularTime.Gowdy.Shared
open Real Set
set_option maxHeartbeats 900000

variable {T X : Type*} {P E r t : ℝ} {g c d : X → ℝ}

/-- Two hidden labels with a common reference force error 1/4.
An observation typical of a third label makes the inequality strict. -/
theorem strict_shared {x y : X} (hx : c x = 0) (hy : d y = 0)
    (hE : 0 < E) (ht : t ∈ Ioc (0:ℝ) 1) (hc : t*c y ≤ E)
    (h₂ : Two c (fun z => (g z-2)^2) E r)
    (h₃ : Two c (fun z => (g z-3)^2) E r)
    (h₄ : Two d (fun z => (g z-4)^2) E r) :
    1/4 + t/4 ≤ r := by
  by_cases hr : 1 ≤ r
  · linarith only [ht.2,hr]
  have ha : (g y-4)^2 ≤ r := h₄.point (hy.trans_le hE.le)
  have h1 : 3 ≤ g y := by nlinarith only [ha,lt_of_not_ge hr]
  have h2 : (1-t)*c x+t*c y ≤ E := by simpa [hx] using hc
  have hh : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have h3 : 1/4 ≤ (g y-5/2)^2 := by nlinarith only [h1]
  linarith only [h₂ x y t hh h2,h₃ x y t hh h2,mul_le_mul_of_nonneg_left h3 ht.1.le,
    mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg (g x-5/2))]

/-- Use one slope for the inner pair, another for the outer pair. -/
theorem split_slopes (hP : 0 < P) (v : T → ℝ) (c : T → X → ℝ)
    (k : T → ℝ) (hk : ∀ i, k i = 1/16 ∨ k i = 9/4) (hn : ∀ i x, 0 ≤ c i x)
    (hp : ∀ i j x, ∃ b : ℝ, 0 ≤ b ∧ 2*√b ≤ √(c i x)+√(c j x) ∧
      ((v i-v j)/2)^2 ≤ 37/144 + min (k i) (k j)/P * (b-P/9) ∧
      (k i = k j ∨ ((v i-v j)/2)^2 ≤ min (k i) (k j)/P * b)) :
    widthTest v c (P/9) (37/144) (fun i => k i/P) := by
  have hk' (i : T) : 0 ≤ k i/P ∧ k i/P*(P/9) ≤ 37/144 := by
    have h : k i/P*(P/9) = k i/9 := by field_simp
    rw [h]
    rcases hk i with he|he <;> rw [he] <;> constructor <;> first | positivity | norm_num
  refine ⟨hk',fun i j x => ?_⟩
  obtain ⟨b,hb,ht,he,hd⟩ := hp i j x
  let a := min (k i) (k j)/P
  have hi : a ≤ k i/P := div_le_div_of_nonneg_right (min_le_left _ _) hP.le
  have hj : a ≤ k j/P := div_le_div_of_nonneg_right (min_le_right _ _) hP.le
  have hk0 (s : T) : 0 ≤ k s := by rcases hk s with h|h <;> rw [h] <;> norm_num
  have ha : 0 ≤ a := div_nonneg (le_min (hk0 i) (hk0 j)) hP.le
  dsimp only [radius]
  rcases hd with h|h
  · rw [h,min_self] at he
    rw [h]
    have hh := Real.le_sqrt_of_sq_le (show (|v i-v j|/2)^2 ≤
      37/144 + k j/P * (b-P/9) by rw [div_pow,sq_abs,← div_pow]; exact he)
    have hs := weighted_roots (I:=Unit) (w:=fun _ => 1) (fun _ => zero_le_one)
      (hk' j).1 (sub_nonneg.mpr (hk' j).2)
      (fun _ => c i x) (fun _ => c j x) (fun _ => b)
      (fun _ => hn _ _) (fun _ => hn _ _) (fun _ => hb) (fun _ => ht)
    simp only [Fintype.sum_unique,one_mul] at hs
    have hId (z : ℝ) : 37/144 - k j/P*(P/9) + k j/P*z = 37/144 + k j/P*(z-P/9) := by ring
    simp_rw [hId] at hs
    linarith only [hh,hs]
  · have hh := Real.le_sqrt_of_sq_le (show (|v i-v j|/2)^2 ≤ a*b by
      rw [div_pow,sq_abs,← div_pow]; exact h)
    have hu (s : T) (hs : a ≤ k s/P) :
        √a * √(c s x) ≤ √(37/144 + k s/P*(c s x-P/9)) := by
      rw [← Real.sqrt_mul ha]
      exact Real.sqrt_le_sqrt (by linarith only [(hk' s).2,mul_le_mul_of_nonneg_right hs (hn s x)])
    rw [Real.sqrt_mul ha] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg a),hu i hi,hu j hj]

theorem pair_mix {v p : T → ℝ} {i j : T}
    (hP : 0 < P) (hi : p i = 0) (hj : p j = P)
    (hi' : v i = 1/4) (hj' : v j = 9/4)
    (hl : ∀ s, v s ≤ 1/4 + (2/P)*p s) :
    Two p v (P/9) r ↔ 17/36 ≤ r := by
  constructor
  · intro h
    have hu := h i j (1/9) (by constructor <;> norm_num) (by rw [hi,hj]; linarith)
    rw [hi',hj'] at hu
    linarith
  · intro h
    have he : 2/P*(P/9) = 2/9 := by field_simp
    refine Majorant.two (a:=2/P) ⟨by positivity,by linarith,fun z => ?_⟩
    linarith only [hl z,he,h]

end ModularTime.Gowdy.Shared
