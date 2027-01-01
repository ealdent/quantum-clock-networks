import OscillatorProfileMoving

/-! # Exact kernel of the local phase action -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


theorem phase_trivial {L : R} (e : cosProfile L = 1) : sinProfile L = 0 := by
  apply eval_ext
  intro x
  rw [sin_eval,map_zero]
  exact Real.sin_eq_zero_iff_cos_eq.mpr (.inl (by rw [←cos_eval,e,map_one]))

/-- Smoothness forces a single winding integer over the whole torus.
We use the axis derivatives and connectedness encoded by scalar_of_d_zero. -/
theorem phase_iff (L : R) :
    cosProfile L = 1 ↔ ∃ k : ℤ, ∀ x, eval x L = (k:ℝ) * (2*Real.pi) := by
  constructor
  · intro h
    have d (i : I) : chart.d i L = 0 := by
      have e := d_sin i L
      rw [phase_trivial h,map_zero,h,mul_one] at e
      exact e.symm
    have s := scalar_of_d_zero L d
    have c : Real.cos (avg L) = 1 := by
      have e := congrArg (eval 0) h
      rw [cos_eval,map_one,s,AlgHom.commutes] at e
      exact e
    obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp c
    exact ⟨k,fun x => by rw [s,AlgHom.commutes,hk]; rfl⟩
  · rintro ⟨k,h⟩
    exact eval_ext fun x => by
      rw [cos_eval,map_one]
      exact (Real.cos_eq_one_iff _).mpr ⟨k,(h x).symm⟩

theorem spin_trivial {L : R} (h : cosProfile L = 1) (p : P) : spin L p = p := by
  induction p using creation_induction with
  | const z => exact spin_lit _ _
  | add p q ih ik => rw [map_add,ih,ik]
  | scale a p ih => rw [map_smul,ih]
  | step f p ih =>
    rw [spin_rise,ih,h,phase_trivial h,one_mul,zero_mul,rise_zero,smul_zero,add_zero]

theorem spin_field (L f : R) :
    spin L (field f) = field (cosProfile L * f) + Complex.I • field (sinProfile L * f) := by
  have a (g : R) : rise g 1 = field g := by rw [rise_apply,mul_one,d_one,sub_zero]
  have b : spin L 1 = 1 := spin_lit L 1
  rw [←a f,spin_rise,b,a,a]

/-- A single creation with everywhere positive smearing detects the entire
kernel of the phase representation. -/
theorem spin_fixed_iff {f : R} (h : Positive f) (L : R) :
    spin L (field f) = field f ↔ cosProfile L = 1 := by
  refine ⟨fun e => ?_,fun a => spin_trivial a _⟩
  let g := cosProfile L * f - f
  have t := congrArg (fun p => ⟪embed (field g),embed p⟫_ℂ) e
  simp only [spin_field,map_add,map_smul,inner_add_right,inner_smul_right,embed_field] at t
  have a := congrArg Complex.re t
  simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] at a
  have z : g = 0 := by
    by_contra hg
    have w : avg (g*g) = 0 := by
      change avg (g * (cosProfile L * f - f)) = 0
      rw [mul_sub,map_sub,a,sub_self]
    exact (variance_pos hg).ne' w
  apply eval_ext
  intro x
  have b := congrArg (eval x) (sub_eq_zero.mp z)
  rw [map_mul] at b
  rw [map_one]
  exact mul_right_cancel₀ (h x).ne' (b.trans (one_mul _).symm)

theorem state_trivial (m c : ℝ) (σ τ : R) (h : cosProfile (m • -elapsed c σ τ) = 1)
    (ψ : Space) : state m c σ τ ψ = ψ := by
  apply test_ext
  intro p
  rw [←state_move m c τ σ,state_core,onCore,spin_trivial]
  apply eval_ext
  intro x
  rw [cos_eval,elapsed_reverse c σ τ,neg_neg,←Real.cos_neg,←map_neg,←smul_neg,
    ←cos_eval,h]

#print axioms phase_iff
#print axioms spin_fixed_iff
#print axioms state_trivial
end ADM.Quantum.HalfFock.Oscillator.Profile
