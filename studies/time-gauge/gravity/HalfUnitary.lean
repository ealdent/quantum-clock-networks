import HalfUnitaryStrong
import HalfUnitaryGenerator

/-! # Smooth lapses and the regular Weyl representation
Exact domain covariance rules out eigenvectors anywhere in the Hilbert
space, without requiring a polynomial representative for the state.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace Filter
open scoped InnerProductSpace Topology ComplexConjugate
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 230000

theorem T_line (f : R) (x : Space) : Continuous (fun t : ℝ => T (t • f) x) := by
  simpa only [Function.comp_apply,map_smul,profile.apply_symm_apply] using
    (T_strong x).comp (continuous_id.smul (continuous_const (y:=profile.symm f)) :
      Continuous (fun t : ℝ => t • profile.symm f))

theorem graph_U (f g : R) {x y : Space} (h : (x,y) ∈ fieldGraph g) :
    (U f x,U f y) ∈ fieldGraph g := by
  apply (generator_zero_iff _ _ _).mpr
  have hd := ((U f).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    0 ((generator_zero_iff g x y).mp h)
  change HasDerivAt (fun s : ℝ => U f (U (s • g) x)) (U f ((-Complex.I) • y)) 0 at hd
  rw [map_smul] at hd
  apply hd.congr_of_eventuallyEq
  refine Eventually.of_forall fun s => ?_
  change U (s • g) (U f x) = U f (U (s • g) x)
  rw [U_add,U_add,add_comm]

theorem graph_translate (f g : R) {x y : Space} (h : (x,y) ∈ fieldGraph g) :
    (T f x,T f y + B f g • T f x) ∈ fieldGraph g := by
  apply (generator_zero_iff _ _ _).mpr
  have hd := ((T f).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    0 ((generator_zero_iff g x y).mp h)
  change HasDerivAt (fun s : ℝ => T f (U (s • g) x)) (T f ((-Complex.I) • y)) 0 at hd
  have k := (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const ((-Complex.I)*B f g)).cexp).fun_smul hd
  simp only [Complex.ofReal_zero,Complex.ofReal_one,zero_mul,Complex.exp_zero,one_mul,
    one_smul,zero_smul,U_zero,map_smul] at k
  convert k using 1
  · funext s
    rw [weyl,B_smul,smul_smul,← Complex.exp_add,
      show (s:ℂ)*(-Complex.I*B f g) + Complex.I*(s*B f g) = 0 by ring,Complex.exp_zero,one_smul]
  · rw [smul_add,smul_smul,add_comm]

/-- A nonzero lapse has no sharp normalizable field eigenstates, including
at zero. Translations of an eigenstate by arbitrarily small profiles
would have to be orthogonal to it. -/
theorem no_eigenstate {f : R} (hf : f ≠ 0) {x : Space} {z : ℂ}
    (h : (x,z • x) ∈ fieldGraph f) : x = 0 := by
  by_cases hz : conj z = z
  · have he (s : ℝ) (hs : s ≠ 0) : ⟪x,T (s • f) x⟫_ℂ = 0 := by
      have h' := graph_translate (s • f) f h
      have e := (graph_selfadjoint _ _ _).mp h _ _ h'
      rw [inner_smul_left,hz,map_smul,inner_add_right,inner_smul_right,inner_smul_right,
        B_symm (s • f),B_smul,B_self] at e
      have hn : (s:ℂ) * (variance f : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hs)
          (Complex.ofReal_ne_zero.mpr (variance_pos hf).ne')
      apply (mul_eq_zero.mp _).resolve_left hn
      linear_combination -e
    have ht := ((continuous_const (y:=x)).inner (𝕜:=ℂ) (T_line f x)).continuousAt
      (x:=(0:ℝ)) |>.continuousWithinAt (s:=Set.Ioi 0)
    rw [ContinuousWithinAt,zero_smul,T_zero] at ht
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    have he' : (fun s => ⟪x,T (s • f) x⟫_ℂ) =ᶠ[𝓝[>] (0:ℝ)] fun _ => 0 :=
      eventually_mem_nhdsWithin.mono (fun s hs => he s (ne_of_gt hs))
    exact tendsto_nhds_unique (ht.congr' he') tendsto_const_nhds
  · have e := (graph_selfadjoint _ _ _).mp h _ _ h
    rw [inner_smul_left,inner_smul_right] at e
    exact inner_self_eq_zero.mp ((mul_eq_mul_right_iff.mp e).resolve_left hz)

/-- A single return test separates the orbit vacuum from any different
lapse profile, without measuring an overall phase. -/
theorem return_probability (f g : R) :
    ‖⟪U f (embed 1),U g (embed 1)⟫_ℂ‖^2 = Real.exp (-avg ((g-f)^2)) := by
  rw [U_move,U_add,add_comm,← sub_eq_add_neg,characteristic,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),sq,← Real.exp_add]
  congr 1
  ring

theorem return_lt_one {f g : R} (h : g ≠ f) :
    ‖⟪U f (embed 1),U g (embed 1)⟫_ℂ‖^2 < 1 := by
  rw [return_probability,Real.exp_lt_one_iff,neg_lt_zero,pow_two]
  exact variance_pos (sub_ne_zero.mpr h)

/-- No nonzero vector returns even projectively under a nonzero lapse.
Continuity of translation near zero forces a putative eigenvector to
have nonzero overlap with its translates there. The Weyl phase would
then be identically one on a neighborhood, contradicting its derivative. -/
theorem no_phase_return {f : R} (hf : f ≠ 0) {x : Space} {z : ℂ}
    (h : U f x = z • x) : x = 0 := by
  by_contra hx
  have he : conj z * z = 1 := by
    have k := (U f).inner_map_map x x
    rw [h,inner_smul_left,inner_smul_right,← mul_assoc] at k
    exact mul_right_cancel₀ (show ⟪x,x⟫_ℂ ≠ 0 from mt inner_self_eq_zero.mp hx)
      (k.trans (one_mul _).symm)
  have hu : ∀ᶠ t : ℝ in 𝓝 0, ⟪x,T (t • f) x⟫_ℂ ≠ 0 := by
    apply ((continuous_const (y:=x)).inner (𝕜:=ℂ) (T_line f x)).continuousAt.eventually_ne
    rw [zero_smul,T_zero]
    exact mt inner_self_eq_zero.mp hx
  have e : (fun t : ℝ => Complex.exp ((t:ℂ)*(Complex.I*B f f))) =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [hu] with t ht
    have k := congrArg (fun v => ⟪U f x,v⟫_ℂ) (weyl (t • f) f x)
    change ⟪U f x,T (t • f) (U f x)⟫_ℂ =
      ⟪U f x,Complex.exp (Complex.I * B (t • f) f) • U f (T (t • f) x)⟫_ℂ at k
    rw [inner_smul_right,LinearIsometryEquiv.inner_map_map,h,map_smul,inner_smul_right,
      inner_smul_left,mul_left_comm,← mul_assoc,he,one_mul,B_symm (t • f),B_smul,
      mul_left_comm Complex.I] at k
    exact mul_right_cancel₀ ht (k.symm.trans (one_mul _).symm)
  have hd := ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (Complex.I*B f f)).cexp
  have h0 := hd.unique ((hasDerivAt_const (0:ℝ) (1:ℂ)).congr_of_eventuallyEq e)
  simp only [Complex.ofReal_zero,Complex.ofReal_one,zero_mul,Complex.exp_zero,one_mul] at h0
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (variance_pos hf).ne') h0

theorem ray_injective {f g : R} {x : Space} (hx : x ≠ 0) {z : ℂ}
    (h : U g x = z • U f x) : g = f := by
  by_contra hn
  apply hx
  refine no_phase_return (sub_ne_zero.mpr hn) (z:=z) ?_
  rw [sub_eq_add_neg,add_comm,← U_add,h,map_smul,U_add,neg_add_cancel,U_zero]

#print axioms return_probability
#print axioms return_lt_one
#print axioms no_phase_return
#print axioms ray_injective
#print axioms graph_U
#print axioms graph_translate
#print axioms no_eigenstate
end ADM.Quantum.HalfFock
