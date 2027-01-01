import DensityCovADMBase

/-!
# Lattice translation momenta forced by a half-density transition

A surviving transition generates a family of equal-norm, mutually
orthogonal vectors indexed by the full momentum lattice. They are
simultaneous eigenvectors of the three coordinate translations on the
quotient. No spectral theorem, domain completion or regularity of the
transition map is assumed.
-/
noncomputable section
namespace ADM.Quantum.DensityCov.Momentum
open TorusSpace
open scoped InnerProductSpace ContDiff
set_option synthInstance.maxHeartbeats 205000
set_option maxHeartbeats 1000000

abbrev Label := Fin 3 → ℤ

private def phase (k : Label) (x : Point) : ℝ := ∑ i, (k i : ℝ) * x i

private theorem phase_smooth (k : Label) : ContDiff ℝ ∞ (phase k) := by
  unfold phase
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i)

private theorem phase_axis (k : Label) (x : Point) (i : Fin 3) (t : ℝ) :
    phase k (x + t • axis i) = phase k x + (k i : ℝ) * t := by
  simp [phase,axis,mul_add,Finset.sum_add_distrib,mul_ite]

private theorem phase_line (k : Label) (x : Point) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => phase k (x + t • axis i)) (k i : ℝ) 0 := by
  simpa only [phase_axis,mul_one] using
    (((hasDerivAt_id' (0 : ℝ)).const_mul (k i : ℝ)).const_add (phase k x))

def sine (k : Label) : R :=
  ⟨fun x => Real.sin (phase k x), (phase_smooth k).sin, by
    intro i x
    simp only [phase_axis,Real.sin_add_int_mul_two_pi]⟩

def cosine (k : Label) : R :=
  ⟨fun x => Real.cos (phase k x), (phase_smooth k).cos, by
    intro i x
    simp only [phase_axis,Real.cos_add_int_mul_two_pi]⟩

private theorem unit_circle (k : Label) :
    cosine k * cosine k + sine k * sine k = 1 := by
  apply eval_ext
  intro x
  rw [map_add,map_mul,map_mul,map_one,← sq,← sq]
  exact Real.cos_sq_add_sin_sq (phase k x)

private theorem ds (k : Label) (i : Fin 3) :
    chart.d i (sine k) = (k i : ℝ) • cosine k := by
  apply eval_ext
  intro x
  have he := (hasDerivAt_axis i (sine k) x 0).unique (phase_line k x i).sin
  simp only [zero_smul,add_zero] at he
  rw [he,map_smul,smul_eq_mul,mul_comm]
  rfl

private theorem dc (k : Label) (i : Fin 3) :
    chart.d i (cosine k) = -(k i : ℝ) • sine k := by
  apply eval_ext
  intro x
  have he := (hasDerivAt_axis i (cosine k) x 0).unique (phase_line k x i).cos
  simp only [zero_smul,add_zero] at he
  rw [he,map_smul,smul_eq_mul,neg_mul,mul_comm,neg_mul]
  rfl

variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {W : Submodule ℂ V} {J : V →ₗ[ℂ] E} {p : V} {A : System (1/2) V}

local instance targetReal : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

/-- Sign chosen for the commutator with +i times the Lie derivative. -/
def mode (A : System (1/2) V) (p : V) (k : Label) : V :=
  A.normal (cosine k) p - Complex.I • A.normal (sine k) p

theorem mode_mem (hm : ∀ f, A.normal f p ∈ W) (k : Label) :
    mode A p k ∈ W := W.sub_mem (hm _) (W.smul_mem _ (hm _))

private theorem eigen_of_action {Y : Type*} [AddCommGroup Y] [Module ℂ Y] {j : V →ₗ[ℂ] Y}
    (k : Label) (i : Fin 3)
    (e : ∀ f : R, j (A.spatial i 1 (A.normal f p)) = Complex.I • j (A.normal (chart.d i f) p)) :
    j (A.spatial i 1 (mode A p k)) = (k i : ℂ) • j (mode A p k) := by
  rw [mode,map_sub,map_smul,map_sub,map_smul,e,e,dc,ds,A.scale,A.scale,
    map_smul,map_smul,map_sub,map_smul,Complex.ofReal_neg,Complex.ofReal_intCast,
    smul_smul,smul_smul,smul_smul,smul_sub,smul_smul]
  simp only [Complex.I_mul_I,neg_one_mul,neg_smul,mul_neg,sub_neg_eq_add]
  rw [mul_comm Complex.I,sub_eq_add_neg,add_comm]

theorem eigen_exact (hp : ∀ i, A.spatial i 1 p = 0)
    (k : Label) (i : Fin 3) : A.spatial i 1 (mode A p k) = (k i : ℂ) • mode A p k := by
  apply eigen_of_action (A := A) (p := p) (j := LinearMap.id) k i
  intro f
  have e := A.bracket i 1 f p
  rwa [hp,map_zero,sub_zero,rho_const] at e

theorem eigen (hn : ∀ i h f, J (A.normal f (A.spatial i h p)) = 0)
    (k : Label) (i : Fin 3) : J (A.spatial i 1 (mode A p k)) = (k i : ℂ) • J (mode A p k) :=
  eigen_of_action k i (fun f => by rw [A.response J p hn,rho_const])

theorem mode_norm (hc : ComplexInvariant (1/2) (A.transition J p)) (k : Label) :
    ‖J (mode A p k)‖ = ‖J (A.normal 1 p)‖ := by
  have h (f g : R) : ⟪J (A.normal f p),J (A.normal g p)⟫_ℂ =
      ((‖J (A.normal 1 p)‖^2 * avg (f*g) : ℝ) : ℂ) := hc.half f g
  have ha := congrArg avg (unit_circle k)
  rw [map_add,avg_one] at ha
  have hi : ⟪J (mode A p k),J (mode A p k)⟫_ℂ = ((‖J (A.normal 1 p)‖^2 : ℝ) : ℂ) := by
    rw [mode,map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
      inner_smul_right,inner_smul_left,inner_smul_left,inner_smul_right,
      Complex.conj_I,h,h,h,h,mul_comm (sine k) (cosine k)]
    rw [eq_sub_of_add_eq ha]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hr := congrArg Complex.re hi
  rw [Complex.ofReal_re] at hr
  change RCLike.re ⟪J (mode A p k),J (mode A p k)⟫_ℂ = _ at hr
  rw [inner_self_eq_norm_sq] at hr
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hr

theorem orthogonal (hn : ∀ i h f, J (A.normal f (A.spatial i h p)) = 0)
    (hm : ∀ f, A.normal f p ∈ W)
    (hd : ∀ i, SymmetricOn W J (A.spatial i 1)) {k l : Label} (hkl : k ≠ l) :
    ⟪J (mode A p k),J (mode A p l)⟫_ℂ = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hkl
  have e := hd i (mode_mem hm k) (mode_mem hm l)
  rw [eigen hn,eigen hn,inner_smul_left,inner_smul_right,map_intCast,
    ← sub_eq_zero,← sub_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hi))

/-- No coordinate translation generator can be bounded on this sector when the response survives. -/
theorem unbounded (hn : ∀ i h f, J (A.normal f (A.spatial i h p)) = 0)
    (hs : A.PairSymmetry J p) (hm : ∀ f, A.normal f p ∈ W)
    (h1 : J (A.normal 1 p) ≠ 0) (i : Fin 3) (C : ℝ) :
    ∃ v ∈ W, C * ‖J v‖ < ‖J (A.spatial i 1 v)‖ := by
  obtain ⟨n,hn'⟩ := exists_nat_gt C
  let k : Label := fun _ => n
  refine ⟨mode A p k,mode_mem hm k,?_⟩
  rw [eigen hn,norm_smul,mode_norm (A.covariant J p hn hs)]
  apply mul_lt_mul_of_pos_right _ (norm_pos_iff.mpr h1)
  simpa [k] using hn'

#print axioms eigen_exact
#print axioms eigen
#print axioms mode_norm
#print axioms orthogonal
#print axioms unbounded
end ADM.Quantum.DensityCov.Momentum
