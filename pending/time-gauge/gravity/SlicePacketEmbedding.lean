import SlicePacketTopology

/-! The E-valued packet and its exact covariance on all vectors. -/
noncomputable section
namespace ADM.Slice.Packet
open Filter Set WaveSharp
open scoped Topology Real ComplexConjugate InnerProductSpace
open LocalAction.Torus (chord chord_gt_iff chord_symm)
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 920000
variable {R : ℝ} {x y : X}

/-- Absolute values of box Fourier coefficients give the same overlap kernel.
Each nonzero mode carries an independent copy of the input space. -/
def amp (R : ℝ) (x : X) (k : Mode) : ℂ :=
  if 0 < R ∧ R ≤ 1 then (Real.sqrt (sizes R k.val) : ℂ) * phase (angle k.val x) else 0

theorem amp_move (R : ℝ) (d x : X) (k : Mode) :
    phase (angle k.val d) * amp R x k = amp R (d+x) k := by
  unfold amp
  split
  · rw [angle_add,phase_add,mul_left_comm]
  · rw [mul_zero]

theorem amp_link (hR : 0 < R) (hu : R ≤ 1) (x y : X) (k : Mode) :
    conj (amp R x k) * amp R y k = term R (y-x) k.val := by
  rw [amp,amp,if_pos ⟨hR,hu⟩,if_pos ⟨hR,hu⟩,map_mul,Complex.conj_ofReal,← phase_neg,
    term,angle_sub,sub_eq_neg_add,phase_add,mul_mul_mul_comm,← sq,← Complex.ofReal_pow,
    Real.sq_sqrt (sizes_nonneg _ _),mul_comm]

theorem link_sum (R : ℝ) (x y : X) :
    HasSum (fun k => conj (amp R x k) * amp R y k) (κ R x y:ℂ) := by
  by_cases h : 0 < R ∧ R ≤ 1
  · simpa only [amp_link h.1 h.2] using κ_sum h.1 h.2 x y
  · simp [κ,amp,h]
    exact hasSum_zero

theorem amp_sum (R : ℝ) (x : X) :
    HasSum (fun k => ‖amp R x k‖^2) (κ R x x) := by
  by_cases h : 0 < R ∧ R ≤ 1
  · rw [κ_self h.1 h.2]
    refine (mass_sum h.1 h.2).congr_fun fun k => ?_
    rw [amp,if_pos h,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (sizes_nonneg _ _)]
  · simp [κ,amp,h]
    exact hasSum_zero

theorem κ_nonneg (R : ℝ) (x : X) : 0 ≤ κ R x x :=
  by
    rw [← (amp_sum R x).tsum_eq]
    exact tsum_nonneg fun _ => sq_nonneg _

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem scaled_mass (R : ℝ) (x : X) (v : E) :
    HasSum (fun k => ‖amp R x k • v‖^2) (κ R x x * ‖v‖^2) := by
  simpa only [norm_smul,mul_pow] using (amp_sum R x).mul_right (‖v‖^2)

/-- A linear map before applying its norm estimate. -/
def synthesis (R : ℝ) (x : X) : E →ₗ[ℂ] Space E where
  toFun v := ⟨fun k => amp R x k • v,memℓp_gen (by
    simpa using (scaled_mass R x v).summable)⟩
  map_add' v w := by
    apply lp.ext
    funext k
    exact smul_add (amp R x k) v w
  map_smul' z v := by
    apply lp.ext
    funext k
    exact smul_comm (amp R x k) z v

theorem synthesis_norm (R : ℝ) (x : X) (v : E) :
    ‖synthesis R x v‖ = Real.sqrt (κ R x x) * ‖v‖ := by
  have hn : ‖synthesis R x v‖^2 = ∑' k, ‖amp R x k • v‖^2 := by
    simpa using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (synthesis R x v)
  rw [(scaled_mass R x v).tsum_eq] at hn
  rw [← Real.sqrt_sq (norm_nonneg (synthesis R x v)),hn,Real.sqrt_mul (κ_nonneg R x),
    Real.sqrt_sq (norm_nonneg v)]

def ζ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (R : ℝ) (x : X) :
    E →L[ℂ] Space E :=
  (synthesis (E:=E) R x).mkContinuous (Real.sqrt (κ R x x)) (fun v => (synthesis_norm R x v).le)

theorem ζ_apply (R : ℝ) (x : X) (v : E) (k : Mode) :
    ζ E R x v k = amp R x k • v := rfl

theorem move (R : ℝ) (d x : X) (v : E) :
    U E d (ζ E R x v) = ζ E R (d+x) v := by
  apply lp.ext
  funext k
  rw [U_apply,ζ_apply,ζ_apply,smul_smul,amp_move]

theorem overlap (R : ℝ) (x y : X) (v w : E) :
    ⟪ζ E R x v,ζ E R y w⟫_ℂ = (κ R x y : ℂ) * ⟪v,w⟫_ℂ := by
  apply (lp.hasSum_inner (𝕜:=ℂ) (ζ E R x v) (ζ E R y w)).unique
  refine ((link_sum R x y).mul_right ⟪v,w⟫_ℂ).congr_fun fun k => ?_
  rw [ζ_apply,ζ_apply,inner_smul_left,inner_smul_right,mul_assoc]

theorem norm_sq (hR : 0 < R) (hu : R ≤ 1) (x : X) (v : E) :
    ‖ζ E R x v‖^2 = ((π/R)^3-1)*‖v‖^2 := by
  change ‖synthesis R x v‖^2 = _
  rw [synthesis_norm,mul_pow,Real.sq_sqrt (κ_nonneg R x),κ_self hR hu]

#print axioms amp_link
#print axioms link_sum
#print axioms synthesis_norm
#print axioms move
#print axioms overlap
#print axioms norm_sq
end ADM.Slice.Packet
