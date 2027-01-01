import SignalInfo.Sharp.Curve

/-! # A Hermitian moment test for entropy

Only an upper bound on the eigenvalues is needed. With respect to the
reference state the second moment is at most the first. This gives the
same exponential bound as a projection of the same mean. -/
noncomputable section
namespace SignalRead.Sharp
open SignalRead.Extension SignalRead.GMT SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

private theorem nonnegFromZero {f g : ℝ → ℝ} (der : ∀ s, HasDerivAt f (g s) s)
    (zero : f 0 = 0) (pos : ∀ s, 0 ≤ s → 0 ≤ g s) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have m := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    (show ContinuousOn f (Set.Ici 0) from fun s _ => (der s).continuousAt.continuousWithinAt)
    (fun s _ => (der s).differentiableAt.differentiableWithinAt)
    (fun s hs => (der s).deriv.symm ▸ pos s (interior_subset hs))
  exact zero.symm.trans_le (m (Set.left_mem_Ici) ht ht)

/-- The quadratic and exponential agree at 0 and 1. For fixed x the gap
and its slope vanish at time zero, and its second derivative is nonnegative. -/
theorem expQuadratic {t x : ℝ} (ht : 0 ≤ t) (hx : x ≤ 1) :
    Real.exp (t*x) ≤ 1 + t*x + (Real.exp t - 1 - t)*x^2 := by
  let f (s : ℝ) := 1 + s*x + (Real.exp s - 1 - s)*x^2 - Real.exp (s*x)
  let g (s : ℝ) := x + (Real.exp s - 1)*x^2 - Real.exp (s*x)*x
  have df (s : ℝ) : HasDerivAt f (g s) s := by
    have u := (hasDerivAt_id' s).mul_const x
    convert (((u.const_add 1).add
      ((((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id' s)).mul_const (x^2))).sub
        u.exp) using 1
    simp [g]
  have dg (s : ℝ) : HasDerivAt g ((Real.exp s - Real.exp (s*x))*x^2) s := by
    convert (((((Real.hasDerivAt_exp s).sub_const 1).mul_const (x^2)).const_add x).sub
      (((hasDerivAt_id' s).mul_const x).exp.mul_const x)) using 1
    ring
  apply sub_nonneg.mp
  refine nonnegFromZero df (by simp [f]) (fun s hs => ?_) ht
  exact nonnegFromZero dg (by simp [g]) (fun u hu => mul_nonneg
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_of_le_one_right hu hx))) (sq_nonneg x)) hs

variable {E : Type} [Fintype E] [DecidableEq E] {X T Y : CMat E}

private theorem nonnegDiagonal (ps : X.PosSemidef) (i : E) : 0 ≤ (X i i).re := by
  rw [spec ps.isHermitian,row_at,Complex.ofReal_re]
  exact row_ge _ ps.eigenvalues_nonneg _

theorem momentLe (ps : X.PosSemidef) (tr : X.trace = 1)
    (k : T.IsHermitian) (kt : ∀ i, k.eigenvalues i ≤ 1) : (X*T).trace.re ≤ 1 := by
  let U := k.eigenvectorUnitary
  have c : (U.valᴴ * X * U.val).trace.re = 1 := by
    rw [trace_mul_cycle,right,Matrix.one_mul,tr,Complex.one_re]
  rw [spec k,pin,← c,Matrix.trace,Complex.re_sum]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right
    (nonnegDiagonal (ps.conjTranspose_mul_mul_same U.val) i) (kt i)

private theorem scaledExp (k : T.IsHermitian) (t : ℝ) :
    exp ℝ (t • T) = inBasis k.eigenvectorUnitary (fun i => Real.exp (t*k.eigenvalues i)) := by
  let V := k.eigenvectorUnitary
  let u : (CMat E)ˣ := ⟨V.val,V.valᴴ,right V,left V⟩
  have sc : t • D k.eigenvalues = D (fun i => t*k.eigenvalues i) := by
    ext i j
    by_cases e : i = j <;> simp [D,e,Complex.real_smul]
  have eq := exp_units_conj ℝ u (D (fun i => t*k.eigenvalues i))
  rw [exponential] at eq
  conv_lhs => rw [spec k,← Matrix.smul_mul,← Matrix.mul_smul,sc]
  exact eq

/-- The reference Y can be singular and need not commute with T. -/
theorem momentExp (y : Y.PosSemidef) (k : T.IsHermitian) (kt : ∀ i, k.eigenvalues i ≤ 1)
    {z : ℝ} (eq : (Y*T).trace.re = z) (second : (Y*(T*T)).trace.re ≤ z)
    {t : ℝ} (ht : 0 ≤ t) :
    (Y * exp ℝ (t • T)).trace.re ≤ Y.trace.re + (Real.exp t - 1)*z := by
  let U := k.eigenvectorUnitary
  let v := k.eigenvalues
  let w (i : E) := ((U.valᴴ * Y * U.val) i i).re
  have wp := nonnegDiagonal (y.conjTranspose_mul_mul_same U.val)
  have sw : ∑ i, w i = Y.trace.re := by
    change (∑ i, (diag (U.valᴴ * Y * U.val) i).re) = _
    rw [← Complex.re_sum,← Matrix.trace,trace_mul_cycle,right,Matrix.one_mul]
  have c : T = inBasis U v := spec k
  have s1 : ∑ i, w i * v i = z := by rwa [c,inBasis,pin] at eq
  have s2 : ∑ i, w i * (v i)^2 ≤ z := by
    simp only [sq]
    rwa [c,inBasis_mul,inBasis,pin] at second
  have p : 0 ≤ Real.exp t - 1 - t := by linarith [Real.add_one_le_exp t]
  rw [scaledExp k,inBasis,pin]
  calc
    _ ≤ ∑ i, w i * (1 + t*v i + (Real.exp t - 1 - t)*(v i)^2) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (expQuadratic ht (kt i)) (wp i)
    _ = Y.trace.re + t*z + (Real.exp t - 1 - t)*(∑ i, w i * (v i)^2) := by
      rw [← sw,← s1,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left s2 p]

/-- Weighted Gibbs in an arbitrary orthonormal basis of the reference. -/
theorem gibbsBasis (ps : X.PosSemidef) (tr : X.trace = 1) (k : T.IsHermitian)
    (V : Frame E) (q : E → ℝ) (hq : ∀ i, 0 ≤ q i)
    (supp : ∀ i, q i = 0 → (V.valᴴ * X * V.val) i i = 0) {L : ℝ} (pos : 0 < L)
    (bound : (inBasis V q * exp ℝ T).trace.re ≤ L) :
    vNEntropy ps.isHermitian + (∑ i, ((V.valᴴ * X * V.val) i i).re * Real.log (q i)) +
      (X * T).trace.re ≤ Real.log L := by
  have p := ps.conjTranspose_mul_mul_same V.val
  have tx : (V.valᴴ * X * V.val).trace = 1 := by
    rw [trace_mul_cycle,right,Matrix.one_mul,tr]
  have ht : (V.valᴴ * T * V.val).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      k.eq,← Matrix.mul_assoc]
  have part : ∑ i, q i * (exp ℝ (V.valᴴ * T * V.val) i i).re ≤ L := by
    let u : (CMat E)ˣ := ⟨V.valᴴ,V.val,left V,right V⟩
    have e : exp ℝ (V.valᴴ * T * V.val) = V.valᴴ * exp ℝ T * V.val :=
      exp_units_conj ℝ u T
    rw [trace_mul_comm,inBasis,pin] at bound
    simp only [e]
    simpa only [mul_comm] using bound
  have g := gibbs p tx ht q hq supp pos part
  have v : (V.valᴴ)ᴴ * V.valᴴ = 1 := by rw [conjTranspose_conjTranspose,right]
  have c := entropyIso v ps p.isHermitian (by rw [conjTranspose_conjTranspose])
  rw [c,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ V.val V.valᴴ,
    right,Matrix.mul_one,trace_mul_cycle,← Matrix.mul_assoc V.val V.valᴴ,right,Matrix.one_mul] at g
  exact g

variable {n : ℕ} [NeZero n] {a z : ℝ}

/-- Optimize the exponential test on the increasing side, including a = 1. -/
theorem momentConjugate (hn : 2 ≤ n) (hz : 0 < z) (ha : a ∈ Set.Icc (1/(n:ℝ)) 1)
    {B : ℝ} (upper : ∀ t : ℝ, 0 ≤ t →
      B + t*a ≤ Real.log ((n:ℝ)*z + (Real.exp t - 1)*z)) :
    B ≤ h n a + Real.log z := by
  have cont : IsClosed {x | B ≤ h n x + Real.log z} :=
    isClosed_le continuous_const ((curveContinuous n).add continuous_const)
  have interiorBound (x : ℝ) (lx : 1/(n:ℝ) ≤ x) (ux : x < 1) (le : x ≤ a) :
      B ≤ h n x + Real.log z := by
    let r := rest n x
    have m := sub_pos.mpr (size hn)
    have rm : ((n:ℝ)-1)*r = 1-x := mul_div_cancel₀ _ m.ne'
    have rp : 0 < r := div_pos (sub_pos.mpr ux) m
    have xp := (div_pos one_pos cardPos).trans_le lx
    have rx : r ≤ x := (div_le_iff₀ m).mpr (by linarith [(div_le_iff₀ cardPos).mp lx])
    let t := Real.log x - Real.log r
    have tp : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log rp rx)
    have te : Real.exp t = x / r := by
      unfold t
      rw [← Real.log_div xp.ne' rp.ne',Real.exp_log (by positivity)]
    have p : (n:ℝ)*z + (Real.exp t - 1)*z = z/r := by
      rw [te]
      field_simp
      linear_combination rm
    have wt := (add_le_add_left (mul_le_mul_of_nonneg_left le tp) B).trans (upper t tp)
    rw [p,Real.log_div hz.ne' rp.ne'] at wt
    change B ≤ -(x * Real.log x + ((n:ℝ)-1) * (r * Real.log r)) + Real.log z
    rw [← mul_assoc,rm]
    unfold t at wt
    linarith
  rcases ha.2.eq_or_lt with e|u
  · apply closure_minimal (s := Set.Ioo (1/(n:ℝ)) 1) _ cont
    · rw [closure_Ioo (leftLt hn).ne]
      exact ha
    intro x hx
    exact interiorBound x hx.1.le hx.2 (hx.2.le.trans_eq e.symm)
  exact interiorBound a ha.1 u le_rfl

/-- An observable with spectrum bounded above by one and reference second
moment at most its first gives the binary entropy bound. The reference
has mass n z, direction mean z, and need not have full support. -/
theorem momentEntropyBasis (hn : 2 ≤ n) (ps : X.PosSemidef) (tr : X.trace = 1)
    (k : T.IsHermitian) (kt : ∀ i, k.eigenvalues i ≤ 1)
    (V : Frame E) (q : E → ℝ) (hq : ∀ i, 0 ≤ q i)
    (supp : ∀ i, q i = 0 → (V.valᴴ * X * V.val) i i = 0)
    (hz : 0 < z) (sq : ∑ i, q i = n * z)
    (eq : (inBasis V q * T).trace.re = z) (second : (inBasis V q * (T*T)).trace.re ≤ z)
    (ha : a ∈ Set.Icc (1/(n:ℝ)) 1) (la : a ≤ (X*T).trace.re) :
    vNEntropy ps.isHermitian + (∑ i, ((V.valᴴ * X * V.val) i i).re * Real.log (q i)) ≤
      h n a + Real.log z := by
  apply momentConjugate hn hz ha
  intro t ht
  have m := momentExp (inBasis_pos V hq) k kt eq second ht
  rw [traceBasis,Complex.ofReal_re,sq] at m
  have l : 0 < (n:ℝ)*z + (Real.exp t - 1)*z :=
    add_pos_of_pos_of_nonneg (mul_pos cardPos hz)
      (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)) hz.le)
  have herm : (t • T).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,star_trivial,k.eq]
  have g := gibbsBasis ps tr herm V q hq supp l m
  rw [Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul] at g
  exact (add_le_add_left (mul_le_mul_of_nonneg_left la ht) _).trans g

/-- Specialization to a diagonal reference. -/
theorem momentEntropy (hn : 2 ≤ n) (ps : X.PosSemidef) (tr : X.trace = 1)
    (k : T.IsHermitian) (kt : ∀ i, k.eigenvalues i ≤ 1)
    (q : E → ℝ) (hq : ∀ i, 0 ≤ q i) (supp : ∀ i, q i = 0 → X i i = 0)
    (hz : 0 < z) (sq : ∑ i, q i = n * z)
    (eq : (D q * T).trace.re = z) (second : (D q * (T*T)).trace.re ≤ z)
    (ha : a ∈ Set.Icc (1/(n:ℝ)) 1) (la : a ≤ (X*T).trace.re) :
    vNEntropy ps.isHermitian + (∑ i, (X i i).re * Real.log (q i)) ≤
      h n a + Real.log z := by
  have w := momentEntropyBasis hn ps tr k kt (1 : Frame E) q hq
    (by simpa using supp) hz sq (by simpa [inBasis] using eq)
    (by simpa [inBasis] using second) ha la
  simpa using w

end SignalRead.Sharp
