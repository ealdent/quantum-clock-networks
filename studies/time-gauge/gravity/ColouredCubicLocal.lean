import ColouredCubicFilter

/-! # Momentum-conserving matrix elements of a spatially weighted cubic

All calculations are on finite polynomials, prior to taking cutoffs.
Only the spatial mean of the weight survives in this sector. -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000

open Oscillator.Approx

private theorem mean_mem {F : R → R} (h : Cyl F) :
    (fun x => (avg (F x) : ℂ)) ∈ polys := by
  induction h with
  | const f => exact constant_mem _
  | add _ _ i j =>
    simp only [map_add,Complex.ofReal_add]
    exact polys.add_mem i j
  | step f _ i =>
    simp only [map_smul,smul_eq_mul,Complex.ofReal_mul]
    exact polys.mul_mem (B_mem f) i

def localPoly (m a : ℝ) (n : ℕ) (w : R) (c : ℂ) : P :=
  ⟨moment (colour m a n) w c 3,by
    have h := colour_cyl m a n
    have e : Cyl (fun x => w * colour m a n x ^ 3) := by
      simpa only [pow_succ,pow_zero,one_mul] using (Cyl.const w).mul ((h.mul h).mul h)
    exact polys.mul_mem (constant_mem c) (mean_mem e)⟩

theorem localPoly_apply (m a : ℝ) (n : ℕ) (w : R) (c : ℂ) (x : R) :
    (localPoly m a n w c).val x = c * (avg (w*(colour m a n x)^3) : ℂ) := rfl

private def combine (F : R → R → R → ℂ) (p : Pair) : ℂ :=
  let k := p.1
  let l := p.2
  let j := last p
  (F (cosine k) (cosine l) (cosine j) - F (sine k) (sine l) (cosine j) -
    F (sine k) (cosine l) (sine j) - F (cosine k) (sine l) (sine j)) -
  Complex.I * (F (cosine k) (cosine l) (sine j) + F (sine k) (cosine l) (cosine j) +
    F (cosine k) (sine l) (cosine j) - F (sine k) (sine l) (sine j))

private theorem test_combine (p : Pair) (ψ : Space) :
    ⟪ket p,ψ⟫_ℂ = combine (WhiteCubic.coefficient ψ) p := by
  simp only [ket,create,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    inner_add_left,inner_smul_left,Complex.conj_I,combine,WhiteCubic.coefficient,wick]
  ring_nf
  simp only [Complex.I_sq,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul]]
  ring

theorem invisible_ket {ψ : Space} (h : Invisible ψ) (p : Pair) : ⟪ket p,ψ⟫_ℂ = 0 := by
  rw [test_combine]
  unfold Invisible at h
  simp [combine,h]

private theorem real_product (k l : Label) (w : R) :
    w*cosine k*cosine l*cosine (-(k+l)) - w*sine k*sine l*cosine (-(k+l)) -
    w*sine k*cosine l*sine (-(k+l)) - w*cosine k*sine l*sine (-(k+l)) = w := by
  rw [cos_neg,sin_neg]
  calc
    _ = w * ((cosine k * cosine l - sine k * sine l) * cosine (k+l) +
         (sine k * cosine l + cosine k * sine l) * sine (k+l)) := by ring
    _ = w := by rw [←Fourier.cos_add,←Fourier.sin_add,Fourier.circle,mul_one]

private theorem imag_product (k l : Label) (w : R) :
    w*cosine k*cosine l*sine (-(k+l)) + w*sine k*cosine l*cosine (-(k+l)) +
    w*cosine k*sine l*cosine (-(k+l)) - w*sine k*sine l*sine (-(k+l)) = 0 := by
  rw [cos_neg,sin_neg,Fourier.cos_add,Fourier.sin_add]
  ring

private theorem combine_local (w : R) (c : ℂ) (p : Pair) :
    combine (localForm w c) p = c * (avg w:ℂ) := by
  simp only [combine,last,localForm,←mul_sub,←mul_add,←Complex.ofReal_sub,
    ←Complex.ofReal_add,←map_sub,←map_add,real_product,imag_product,map_zero,
    Complex.ofReal_zero,mul_zero,sub_zero]

private theorem local_real {m : ℝ} (hm : 0 < m) (a : ℝ) (n : ℕ) (w : R) (c : ℂ)
    (p : Pair) (f g h : R)
    (hf : colour m a n f = scale m a p.1 • f)
    (hg : colour m a n g = scale m a p.2 • g)
    (hh : colour m a n h = scale m a (last p) • h) :
    WhiteCubic.coefficient (embed (localPoly m a n w c)) f g h =
      localForm w (6*c*(source m a p:ℂ)) f g h := by
  have e : WhiteCubic.coefficient (embed (localPoly m a n w c)) f g h =
      localForm w (6*c) (colour m a n f) (colour m a n g) (colour m a n h) :=
    coefficient_of_third (third_moment (colour m a n) w f g h c)
  have eq : source m a p = scale m a p.1 * scale m a p.2 * scale m a (last p) := by
    rw [source,Real.sqrt_mul (mul_pos (covariance_pos hm a _) (covariance_pos hm a _)).le,
      Real.sqrt_mul (covariance_pos hm a _).le]
    rfl
  rw [e,eq,hf,hg,hh,localForm,localForm]
  simp only [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,Complex.ofReal_mul]
  ring

theorem local_read {m : ℝ} (hm : 0 < m) (a : ℝ) (n : ℕ) (w : R) (c : ℂ)
    (p : Pair) (hp : p ∈ band n) :
    ⟪ket p,embed (localPoly m a n w c)⟫_ℂ = 6 * profile m a 0 0 (c*(avg w:ℂ)) p := by
  obtain ⟨⟨i,j⟩,k⟩ := (shell_bounds p n).mp ((mem_band _ _).mp hp)
  rw [test_combine]
  have h (f g u : R) := local_real hm a n w c p f g u
  have e : combine (WhiteCubic.coefficient (embed (localPoly m a n w c))) p =
      combine (localForm w (6*c*(source m a p:ℂ))) p := by
    simp only [combine]
    rw [h _ _ _ (colour_cos _ _ _ i) (colour_cos _ _ _ j) (colour_cos _ _ _ k),
        h _ _ _ (colour_sin _ _ _ i) (colour_sin _ _ _ j) (colour_cos _ _ _ k),
        h _ _ _ (colour_sin _ _ _ i) (colour_cos _ _ _ j) (colour_sin _ _ _ k),
        h _ _ _ (colour_cos _ _ _ i) (colour_sin _ _ _ j) (colour_sin _ _ _ k),
        h _ _ _ (colour_cos _ _ _ i) (colour_cos _ _ _ j) (colour_sin _ _ _ k),
        h _ _ _ (colour_sin _ _ _ i) (colour_cos _ _ _ j) (colour_cos _ _ _ k),
        h _ _ _ (colour_cos _ _ _ i) (colour_sin _ _ _ j) (colour_cos _ _ _ k),
        h _ _ _ (colour_sin _ _ _ i) (colour_sin _ _ _ j) (colour_sin _ _ _ k)]
  rw [e,combine_local,profile,amplitude,neg_zero,Real.rpow_zero,Real.rpow_zero,mul_one,mul_one]
  ring

#print axioms localPoly_apply
#print axioms invisible_ket
#print axioms local_read
end ADM.Quantum.HalfFock.ColouredCubic
