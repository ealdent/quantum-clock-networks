import LatticeTTNonlocal
import TensorFormHelicity

/-! # No finite differential realization of the infinite form

Even its real diagonal measurements on the two phases of any one
normalized TT ray are enough. The result includes the entire closed
right half-plane of extension parameters. -/
noncomputable section
namespace ADM.Quantum.LatticeTT
open TorusSpace Wheeler
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

private theorem even_obstruction (P : Polynomial ℝ) (a b c : ℝ)
    (h : ∀ k : ℕ, 0 < k →
      P.eval ((k:ℝ)^2) * ((1+(k:ℝ)*a)^2 + ((k:ℝ)*b)^2)
        = c * (k:ℝ)^3 * (1+(k:ℝ)*a)) : c = 0 := by
  let D := (1 + Polynomial.X * Polynomial.C a)^2 +
    (Polynomial.X * Polynomial.C b)^2
  have he : P.comp (Polynomial.X^2) * D =
      Polynomial.C c * Polynomial.X^3 * (1 + Polynomial.X * Polynomial.C a) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (fun k : ℕ => ((k+1:ℕ):ℝ)) := by
      intro x y e
      exact Nat.succ.inj (Nat.cast_injective (R := ℝ) e)
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨k,rfl⟩
    simp only [Set.mem_setOf_eq,D,Polynomial.eval_comp,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_add,
      Polynomial.eval_one]
    exact h (k+1) (Nat.succ_pos _)
  have e (t : ℝ) : P.eval (t^2) * ((1+t*a)^2+(t*b)^2) = c*t^3*(1+t*a) := by
    have r := congrArg (fun q : Polynomial ℝ => q.eval t) he
    simpa only [D,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_one] using r
  have odd (t : ℝ) : 2*c*t^3*(1 + (b^2-a^2)*t^2) = 0 := by
    have en := e (-t)
    rw [neg_sq] at en
    linear_combination ((1+t*a)^2+(t*b)^2) * en - ((1-t*a)^2+(t*b)^2) * (e t)
  linear_combination (2/3:ℝ) * (odd 1) - (1/48:ℝ) * (odd 2)

theorem symbol_clear {z : ℂ} (hz : 0 ≤ z.re) {k : ℝ} (hk : 0 ≤ k) :
    (TensorForm.symbol z k).re * ((1+k*z.re)^2+(k*z.im)^2) = k^3*(1+k*z.re) := by
  have hn := Complex.normSq_pos.mpr (TensorForm.denominator_ne hz hk)
  have e : (TensorForm.symbol z k).re * Complex.normSq (1+(k:ℂ)*z)
      = k^3 * (1+(k:ℂ)*z).re := by
    rw [TensorForm.symbol,← Complex.ofReal_pow,Complex.div_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,zero_div,add_zero,div_mul_cancel₀ _ hn.ne']
  simpa only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,
    Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero,zero_add,pow_two] using e

/-- A nonzero multiple of the measured response is impossible for a finite
differential Hessian. The comparison uses only the two real quadratures
of one arbitrary normalized TT tensor on an arbitrary nonzero ray. -/
theorem response_ray {p : Lattice} (hp : p ≠ 0) {A : Tensor ℝ} (ha : TT p A)
    (hu : pair A A = 2) (r : ℝ) {z : ℂ} (hz : 0 ≤ z.re)
    {B : Module.End ℝ (Fields J)} (hb : ∀ j, LocalHessian.Differential (fun v => B v j))
    {c : ℝ} (he : ∀ k : ℕ, 0 < k → ∀ s : ℝ, s = r ∨ s = r + Real.pi/2 →
      let v := mode (k • p) A s
      pairing (B v) v = c * (TensorForm.response z v v).re) : c = 0 := by
  obtain ⟨P,hP⟩ := LocalHessian.trace_polynomial hb (pack (A,0)) p r
  have hc : 2*c*(freq p)^3 = 0 := by
    apply even_obstruction P (freq p*z.re) (freq p*z.im)
    intro k hk
    have ed (s : ℝ) (hs : s = r ∨ s = r + Real.pi/2) :
        LocalHessian.response B (mode (k • p) A s) =
          c * (TensorForm.symbol z ((k:ℝ)*freq p)).re := by
      rw [LocalHessian.response,he k hk s hs,TensorForm.standing_value hz
        (dilate_ne hp hk) (ha.dilate k),hu,freq_dilate]
      norm_num
    rw [← hP,sine_dilate,cosine_dilate,profile_mode,profile_mode,
      ed _ (Or.inl rfl),ed _ (Or.inr rfl)]
    have hq : 0 ≤ (k:ℝ)*freq p := mul_nonneg (Nat.cast_nonneg k) (freq_pos hp).le
    linear_combination 2*c * (symbol_clear hz hq)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right
    (pow_ne_zero _ (freq_pos hp).ne'))).resolve_left (by norm_num)

theorem response_nonlocal {z : ℂ} (hz : 0 ≤ z.re)
    {B : Module.End ℝ (Fields J)} (hb : ∀ j, LocalHessian.Differential (fun v => B v j))
    (he : ∀ v, pairing (B v) v = (TensorForm.response z v v).re) : False := by
  let q : Lattice := fun _ => 1
  have hq : q ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  obtain ⟨A,ha,hu⟩ := exists_normalized hq
  exact one_ne_zero (response_ray hq ha hu 0 hz hb (c := 1)
    (fun _ _ _ _ => (he _).trans (one_mul _).symm))

/-- Failure already for the actual second variation of any integrated
label along the two real quadratures of one TT ray. -/
theorem integrated_ray {p : Lattice} (hp : p ≠ 0) {A : Tensor ℝ} (ha : TT p A)
    (hu : pair A A = 2) (r : ℝ) {z : ℂ} (hz : 0 ≤ z.re)
    (a : HJ.Integrated) {c : ℝ} (he : ∀ k : ℕ, 0 < k → ∀ s : ℝ,
      s = r ∨ s = r + Real.pi/2 →
      let v := mode (k • p) A s
      HasDerivAt (deriv (LocalHessian.ray a.val v)) (c * (TensorForm.response z v v).re) 0) :
    c = 0 := by
  have h := LocalHessian.local_integrated a
  apply response_ray hp ha hu r hz h.rows
  intro k hk s hs
  exact (h.second _).unique (he k hk s hs)

#print axioms integrated_ray
#print axioms symbol_clear
#print axioms response_ray
#print axioms response_nonlocal
end ADM.Quantum.LatticeTT
