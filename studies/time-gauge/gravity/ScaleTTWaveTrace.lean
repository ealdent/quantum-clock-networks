import ScaleTTWaveSites
import EinsteinCollinearSelection
import LatticeTTNonlocal

/-! # Fourier selection for the trace and Einstein cubic on the 3–4–5 family

The band [3n,5n] excludes the second harmonic of any member. This removes
every term with a repeated wave from both trilinear expansions. -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace EinsteinVertex LatticeTT LatticeLift
open LocalHessian (sine cosine)
open EinsteinVertex.Collinear (Related)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

/-- The common contraction in the kinetic and metric-change terms. -/
def waveTrace (A B C : Tensor R) : ℝ := avg (pair A (act B C))

private theorem trace_add₁ (A B C D : Tensor R) :
    waveTrace (A+D) B C = waveTrace A B C + waveTrace D B C := by
  rw [waveTrace,add_pair,map_add]; rfl

private theorem trace_add₂ (A B C D : Tensor R) :
    waveTrace A (B+D) C = waveTrace A B C + waveTrace A D C := by
  rw [waveTrace,add_act,pair_add,map_add]; rfl

private theorem trace_add₃ (A B C D : Tensor R) :
    waveTrace A B (C+D) = waveTrace A B C + waveTrace A B D := by
  rw [waveTrace,act_add,pair_add,map_add]; rfl

private theorem trace_smul (a b c : ℝ) (A B C : Tensor R) :
    waveTrace (a • A) (b • B) (c • C) = (a*b*c) * waveTrace A B C := by
  rw [waveTrace,rate_pair,tensor_cast b,tensor_cast c,scale_act,act_scale,
    ← tensor_cast c,← tensor_cast b,pair_rate,pair_rate,map_smul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,waveTrace]
  ring

theorem waveTrace_cosine (p q r : Lattice) (A B C : Tensor ℝ) :
    waveTrace (tensor p A (Real.pi/2)) (tensor q B (Real.pi/2)) (tensor r C (Real.pi/2)) =
      pair A (act B C) * avg (sine p (Real.pi/2) * cosine q 0 * cosine r 0) := by
  have e : pair (tensor p A (Real.pi/2))
      (act (tensor q B (Real.pi/2)) (tensor r C (Real.pi/2))) =
      pair A (act B C) • (sine p (Real.pi/2) * cosine q 0 * cosine r 0) := by
    have eq (k : Lattice) : sine k (Real.pi/2) = cosine k 0 := by
      simpa only [zero_add] using phase_quarter k 0
    apply eval_ext
    intro x
    simp only [pair,act,tensor,eq q,eq r,map_sum,map_mul,map_smul,smul_eq_mul,
      Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [waveTrace,e,map_smul,smul_eq_mul]

variable {p q r : Lattice} {n : ℕ}

private theorem mean_off (h : ¬Related p q r) (a b c : ℝ) :
    avg (sine p a * cosine q b * cosine r c) = 0 := by
  have h₀ : p+q+r ≠ 0 := fun e => h (.inl e)
  have h₁ : p+q-r ≠ 0 := fun e => h (.inr (.inl (sub_eq_zero.mp e)))
  have h₂ : p-q+r ≠ 0 := by
    rw [show p-q+r = p+r-q by abel]
    exact fun e => h (.inr (.inr (.inl (sub_eq_zero.mp e))))
  have h₃ : p-q-r ≠ 0 := by
    rw [show p-q-r = p-(q+r) by abel]
    exact fun e => h (.inr (.inr (.inr (sub_eq_zero.mp e).symm)))
  simp only [mean_three,resonance,if_neg h₀,if_neg h₁,if_neg h₂,if_neg h₃,add_zero,zero_div]

private theorem no_repeat (hq : q ≠ 0) (hlt : freq q < 2 * freq p) : ¬Related p p q := by
  have h : freq (p+p) = 2 * freq p := by
    simpa only [two_nsmul,Nat.cast_ofNat] using freq_dilate p 2
  intro hr
  rcases hr with e|e|e|e
  · rw [eq_neg_of_add_eq_zero_left e,frequency_neg] at h
    exact hlt.ne h
  · rw [e] at h
    exact hlt.ne h
  · exact hq (add_left_cancel (e.trans (add_zero p).symm))
  · exact hq (add_left_cancel (e.trans (add_zero p).symm))

/-- No polarization assumptions enter Fourier selection. -/
private def OffPair (U V W : Tensor R) : Prop :=
  waveTrace U V W = 0 ∧ ordered U V W = 0

private theorem off_pair (h : ¬Related p q r) (A B C : Tensor ℝ) :
    OffPair (tensor p A (Real.pi/2)) (tensor q B (Real.pi/2)) (tensor r C (Real.pi/2)) := by
  exact ⟨by rw [waveTrace_cosine,mean_off h,mul_zero], Collinear.ordered_off h _ _ _ _ _ _⟩

private def InBand (n : ℕ) (U : Tensor R) : Prop :=
  ∃ (p : Lattice) (A : Tensor ℝ), p ≠ 0 ∧ 3 * (n:ℝ) ≤ freq p ∧ freq p ≤ 5 * (n:ℝ) ∧
    U = tensor p A (Real.pi/2)

private theorem band₁ (hn : 0 < n) : InBand n (wave₁ n) :=
  ⟨k₁ n,A₁,ne₁ hn,(freq₁ n).ge,by rw [freq₁]; linarith,rfl⟩

private theorem band₂ (hn : 0 < n) : InBand n (wave₂ n) :=
  ⟨k₂ n,A₂,ne₂ hn,by rw [freq₂]; linarith,by rw [freq₂]; linarith,rfl⟩

private theorem band₃ (hn : 0 < n) : InBand n (wave₃ n) :=
  ⟨k₃ n,A₃,ne₃ hn,by rw [freq₃]; linarith,(freq₃ n).le,rfl⟩

private theorem repeated (hn : 0 < n) {U V : Tensor R} (hu : InBand n U) (hv : InBand n V) :
    (waveTrace U U V = 0 ∧ ordered U U V = 0) ∧
    (waveTrace U V U = 0 ∧ ordered U V U = 0) ∧
    (waveTrace V U U = 0 ∧ ordered V U U = 0) := by
  obtain ⟨p,A,_,h₁,_,rfl⟩ := hu
  obtain ⟨q,B,hq,_,h₂,rfl⟩ := hv
  have h : ¬Related p p q := no_repeat hq (by linarith [show (0:ℝ) < n by exact_mod_cast hn])
  exact ⟨off_pair h _ _ _,off_pair (fun e => h e.swap) _ _ _,off_pair (fun e => h e.cycle) _ _ _⟩

@[local simp] private theorem entry_last {α : Type} (a : α) (b : Fin 2 → α) :
    Matrix.vecCons a b (2:I) = b 1 := rfl

theorem waveTrace_triangle (hn : 0 < n) :
    waveTrace (wave₁ n) (wave₂ n) (wave₃ n) = -1/4 := by
  have h : pair A₁ (act A₂ A₃) = -1 := by norm_num [pair,act,Fin.sum_univ_three,A₁,A₂,A₃]
  rw [wave₁,wave₂,wave₃,waveTrace_cosine,h,mean_closed (triangle n) (ne₁ hn) (ne₂ hn) (ne₃ hn),
    add_zero,add_zero,Real.sin_pi_div_two]
  ring

private theorem trace_flip₁₂ (U V : Tensor R) {W : Tensor R} (hw : Sym W) :
    waveTrace U V W = waveTrace V U W := by
  rw [waveTrace,pair_act_right,sym_transpose hw,pair_comm,waveTrace]

private theorem trace_flip₁₃ (U : Tensor R) {V : Tensor R} (hv : Sym V) (W : Tensor R) :
    waveTrace U V W = waveTrace W V U := by
  rw [waveTrace,pair_act,sym_transpose hv,pair_comm,waveTrace]

private theorem trace_permutations {U V W : Tensor R} (hu : Sym U) (hv : Sym V) (hw : Sym W)
    {v : ℝ} (h : waveTrace U V W = v) :
    waveTrace U V W = v ∧ waveTrace V U W = v ∧ waveTrace W V U = v ∧
    waveTrace V W U = v ∧ waveTrace W U V = v ∧ waveTrace U W V = v := by
  have h₂ := (trace_flip₁₂ V U hw).trans h
  have h₃ := (trace_flip₁₃ W hv U).trans h
  have h₄ := (trace_flip₁₂ V W hu).trans h₃
  exact ⟨h,h₂,h₃,h₄,(trace_flip₁₃ W hu V).trans h₂,(trace_flip₁₃ U hw V).trans h₄⟩

/-- The six mixed terms each carry the same unweighted trace. -/
theorem waveTrace_sum (hn : 0 < n) (a b c d e f x y z : ℝ) :
    waveTrace (waveSum n a b c) (waveSum n d e f) (waveSum n x y z) =
      -(a*e*z + a*f*y + b*d*z + b*f*x + c*d*y + c*e*x) / 4 := by
  have h₁ := band₁ hn
  have h₂ := band₂ hn
  have h₃ := band₃ hn
  have mixed := trace_permutations (U := wave₁ n) (V := wave₂ n) (W := wave₃ n)
    (tensor_sym _ (tt₁ n).1 _) (tensor_sym _ (tt₂ n).1 _) (tensor_sym _ (tt₃ n).1 _)
    (waveTrace_triangle hn)
  simp (disch := assumption) only [waveSum,trace_add₁,trace_add₂,trace_add₃,trace_smul,
    repeated hn,mixed,mul_zero,zero_add,add_zero]
  ring

theorem einstein_waveSum (hn : 0 < n) (x y z : ℝ) :
    EinsteinVertex.cubic (waveSum n x y z) = x*y*z * (697/100 * (n:ℝ)^2) := by
  have h₁ := band₁ hn
  have h₂ := band₂ hn
  have h₃ := band₃ hn
  rw [← vertex_triangle hn]
  simp (disch := assumption) only [waveSum,EinsteinVertex.cubic,ordered_add₁,ordered_add₂,
    ordered_add₃,ordered_smul,repeated hn,vertex,mul_zero,zero_add,add_zero]
  ring

#print axioms waveTrace_sum
#print axioms einstein_waveSum
#print axioms waveTrace_cosine
#print axioms waveTrace_triangle

end ADM.Quantum.ScaleTT
