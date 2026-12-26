import ClockFlow.Window

/-! The transfer ODE here is a weak identity of a spectral transform.
No motion of the prepared state is required. -/
noncomputable section
namespace ClockFlow.Directional
open Set Real Support
variable {s : ℝ}

theorem empty_window {g : ℝ → ℝ} {k : ℝ} (c : Continuous g)
    (p : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt g (k*g t) t) : g 0 = exp (-k)*g 1 := by
  let f := fun t => exp (-k*t)*g t
  have cont : Continuous f := by unfold f; fun_prop
  have h (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt f 0 x := by
    refine (((hasDerivAt_id' x).const_mul (-k)).exp.fun_mul (p x hx)).congr_deriv ?_
    ring
  obtain ⟨_,_,w⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0)
    zero_lt_one cont.continuousOn h
  simp [f] at w
  linarith

structure Trace (s : ℝ) (f : ℝ → ℂ) (r : ℕ → ℂ) : Prop where
  response : ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ∃ g : ℝ → ℂ,
    g 0 = r n ∧ ‖g 1‖ ≤ A ∧ Continuous g ∧
    (∀ t, HasDerivAt (fun x => (g x).re) (offset s n*(g t).re-(f t).re) t) ∧
    (∀ t, HasDerivAt (fun x => (g x).im) (offset s n*(g t).im-(f t).im) t)

theorem Trace.fast {f : ℝ → ℂ} {r : ℕ → ℂ} (p : Trace s f r) (u : 0 < s)
    (h : ∀ t ∈ Icc (0:ℝ) 1, f t = 0) : Fast (fun n => ‖r n‖) := by
  obtain ⟨A,a,b⟩ := p.response
  intro z hz
  refine ⟨A,fun n => ?_⟩
  obtain ⟨g,e,k,c,x,y⟩ := b n
  have d : g 0 = (exp (-offset s n):ℂ)*g 1 := by
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact empty_window (g := fun x => (g x).re) (k := offset s n) (Complex.continuous_re.comp c) (fun t ht => by simpa [h t (Ioo_subset_Icc_self ht)] using x t)
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact empty_window (g := fun x => (g x).im) (k := offset s n) (Complex.continuous_im.comp c) (fun t ht => by simpa [h t (Ioo_subset_Icc_self ht)] using y t)
  have l : (n:ℝ) ≤ offset s n := by
    unfold offset sample
    have hn := Nat.cast_nonneg (α := ℝ) n
    exact (le_sqrt hn (by nlinarith)).mpr (by nlinarith)
  have w : exp (-offset s n) ≤ exp (-1)^n := by
    rw [← exp_nat_mul,exp_le_exp]
    linarith
  change |‖r n‖| ≤ A*z^n
  rw [← e,d,abs_of_nonneg (norm_nonneg _),norm_mul,Complex.norm_real,norm_eq_abs,
    abs_of_pos (exp_pos _),mul_comm]
  exact mul_le_mul k (w.trans (pow_le_pow_left₀ (exp_pos _).le hz.1.le _))
    (exp_pos _).le a

theorem combine_max {x y : ℕ → ℂ} (h : Fast (fun n => ‖x n‖))
    (k : Fast (fun n => ‖y n‖)) : Fast (fun n => max ‖x n‖ ‖y n‖) := by
  intro z hz
  obtain ⟨A,a⟩ := h z hz
  obtain ⟨B,b⟩ := k z hz
  have p := (exp_pos _).trans hz.1
  refine ⟨max A B,fun n => ?_⟩
  rw [abs_of_nonneg (le_max_of_le_left (norm_nonneg _)),max_mul_of_nonneg _ _ (by positivity)]
  exact max_le_max ((le_abs_self _).trans (a n)) ((le_abs_self _).trans (b n))

theorem recentered {f : ℝ → ℂ} {x y : ℕ → ℂ} (p : 0 < s) (h : quiet f 1 1)
    (q : Trace s f (fun n => -Complex.I*(x n+(offset s n:ℂ)*Complex.I*y n)))
    (k : Trace s (fun t => f (-t)) (fun n => Complex.I*(x n-(offset s n:ℂ)*Complex.I*y n))) :
    Fast (fun n => ‖x n‖) ∧ Fast (fun n => sample s n * ‖y n‖) := by
  have a := q.fast p fun t ht => h t ⟨by linarith [ht.1],ht.2⟩
  have b := k.fast p fun t ht => h (-t) (by constructor <;> linarith [ht.1,ht.2])
  simp only [norm_mul,norm_neg,Complex.norm_I,one_mul] at a b
  exact split_signs p (combine_max a b)

end ClockFlow.Directional
