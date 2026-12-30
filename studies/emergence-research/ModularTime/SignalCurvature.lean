import ModularTime.Wave

/-! Second derivative of a nonnegative Fourier polynomial. Centering the
quadratic form is implicit in the cancellation between the two terms. -/
namespace ModularTime.Mixed
open Real Finset ClockStationary
open scoped ComplexConjugate
noncomputable section
variable {I J T : Type} [Fintype J] [Fintype T] {A : Dates T}
  {x : I → ℝ} {u : I → J → ℂ} {d r : ℝ}

def scale (x : I → ℝ) (c : I → ℂ) (i : I) := (x i:ℂ)*c i

theorem dot_conj (a b : J → ℂ) : conj (dot a b) = dot b a := by
  simp only [dot,map_sum,map_mul,starRingEnd_self_apply,mul_comm]

theorem dot_re (a b : J → ℂ) : (dot a b).re = (dot b a).re := by
  rw [← dot_conj,Complex.conj_re]

theorem curvature (s : Finset I) (u : I → J → ℂ) (x : I → ℝ) (c : I → ℂ) (t : ℝ) :
    let v := twist x c t
    let h := scale x v
    let w := scale x h
    response s u x c 2 t =
      2*size (combine s u h) - 2*(dot (combine s u w) (combine s u v)).re := by
  intro v h w
  have eq (i j : I) : wave (coeff u c i j * freq (x j-x i)^2) (x j-x i) t =
      (2*(conj (h i)*h j*dot (u i) (u j)) -
         conj (w i)*v j*dot (u i) (u j) - conj (v i)*w j*dot (u i) (u j)).re := by
    unfold wave
    congr 1
    rw [mul_right_comm,twist_coeff]
    simp only [h,w,scale,v,map_mul,Complex.conj_ofReal,freq,mul_pow,Complex.I_sq,
      Complex.ofReal_sub]
    ring
  simp only [response,eq,← Complex.re_sum,sum_sub_distrib,← mul_sum,← dot_sum,dot_self]
  rw [Complex.sub_re,Complex.sub_re,dot_re (combine s u v) (combine s u w)]
  simp only [Complex.re_ofNat,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.im_ofNat]
  ring

theorem sq_scale (s : Finset I) (x : I → ℝ) (c : I → ℂ)
    (p : ∀ i ∈ s, |x i| ≤ r) : sq s (scale x c) ≤ r^2 * sq s c := by
  rw [sq,sq,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [scale,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (p i hi) 2)
    (sq_nonneg _)

theorem sq_twist (s : Finset I) (x : I → ℝ) (c : I → ℂ) (t : ℝ) :
    sq s (twist x c t) = sq s c := by
  simp only [sq,twist,norm_mul,phase,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem difference_sq (u v : J → ℂ) (r : ℝ) :
    size (fun j => u j - ↑r*v j) =
      size u - 2*r*(dot u v).re + r^2*size v := by
  let a j := u j - ↑r*v j
  have h : dot a a = dot u u - ↑r * dot u v - ↑r * dot v u + (↑r:ℂ)^2*dot v v := by
    simp only [dot,a,map_sub,map_mul,Complex.conj_ofReal,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [dot_self,dot_self,dot_self] at h
  have p := congrArg Complex.re h
  rw [Complex.add_re, Complex.sub_re,Complex.sub_re,← Complex.ofReal_pow] at p
  simp only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,dot_re v u] at p
  unfold a at p
  linarith

theorem diff_synth (s : Finset I) (u : I → J → ℂ) (x : I → ℝ) (v : I → ℂ)
    (p : ∀ i ∈ s, |x i| ≤ r) (pr : 0 < r) (L : ℝ) (l : 0 ≤ L)
    (y : ∀ e, size (combine s u e) ≤ L * sq s e) :
    let a := combine s u
    let h := scale x v
    let w := scale x h
    size (a h) - (dot (a w) (a v)).re ≤ r^2 * L * sq s v := by
  intro a h w
  let z (i : I) := w i - ↑(r^2)*v i
  have k : a z = fun j => a w j - ↑(r^2)*a v j := by
    funext j
    simp only [a,combine,z,sub_mul,mul_sum,← sum_sub_distrib,mul_assoc]
  have aux : sq s z ≤ r^2*(r^2*sq s v-sq s h) := by
    rw [sq,sq,sq,mul_sum,← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have b : z i = (↑((x i)^2 - r^2) : ℂ) * v i := by
      simp only [z,h,w,scale,Complex.ofReal_sub,Complex.ofReal_pow]
      ring
    rw [b,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simp only [h,scale,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have q : (x i)^2 ≤ r^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (p i hi) 2
    have m := mul_nonneg (mul_nonneg (sq_nonneg (x i)) (sub_nonneg.mpr q)) (sq_nonneg ‖v i‖)
    linarith only [m]
  have g : size (a z) ≤ L*(r^2*(r^2*sq s v-sq s h)) :=
    (y z).trans (mul_le_mul_of_nonneg_left aux l)
  rw [k,difference_sq] at g
  have j : size (a h) ≤ L * sq s h := y h
  apply le_of_mul_le_mul_left _ (pow_pos pr 2)
  linarith only [g,nonneg (a w),mul_nonneg (sq_nonneg (r^2)) (nonneg (a v)),
    mul_le_mul_of_nonneg_left j (sq_nonneg r),
    mul_le_mul_of_nonneg_left (sq_scale s x v p) (mul_nonneg (sq_nonneg r) l)]

theorem Gap.curved (g : Gap A x u d) (s : Finset I) (c : I → ℂ) (t : ℝ)
    (r0 : 0 < r) (p : ∀ i ∈ s, |x i| ≤ r) :
    |response s u x c 2 t| ≤ 2*r^2*(2*r+1)*sq s c := by
  let v := twist x c t
  let h := scale x v
  let w := scale x h
  let a := combine s u
  let L := 2*r+1
  have l : 0 ≤ L := by unfold L;positivity
  have y (e) : size (a e) ≤ L * sq s e := by
    apply synthesize s u e _ l
    intro b
    simpa only [L,show r- -r+1=2*r+1 by ring] using
      g.range s b (neg_le_self r0.le) (fun i hi => abs_le.mp (p i hi))
  have j : size (a v) ≤ L * sq s c := by
    simpa [v,sq_twist] using y v
  have m : size (a w) ≤ L*(r^2*(r^2*sq s c)) := by
    apply (y w).trans
    apply mul_le_mul_of_nonneg_left _ l
    exact (sq_scale s x h p).trans (mul_le_mul_of_nonneg_left (by
      simpa [v,sq_twist] using sq_scale s x v p) (sq_nonneg _))
  have b : |(dot (a w) (a v)).re| ≤ L*(r^2*sq s c) := by
    apply (Complex.abs_re_le_norm _).trans
    have le := (dot_bound _ _).trans (mul_le_mul m j (nonneg _) (by
      have := nnsq s c
      positivity))
    have q := nnsq s c
    exact le_of_sq_le_sq (by linarith only [le]) (by positivity)
  rw [curvature]
  change |2*size (a h)-2*(dot (a w) (a v)).re| ≤ 2*r^2*L*sq s c
  rw [abs_le]
  constructor
  · linarith only [nonneg (a h),(abs_le.mp b).2]
  · have z : size (a h) - (dot (a w) (a v)).re ≤ r^2 * L * sq s v :=
      diff_synth s u x v p r0 L l y
    rw [show sq s v = sq s c from sq_twist s x c t] at z
    linarith only [z]

end
end ModularTime.Mixed
