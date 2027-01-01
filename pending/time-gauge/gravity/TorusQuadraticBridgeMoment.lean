import TorusQuadraticBridgeFlow

/-! A quadratic moment inequality for Gaussian compressions. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}


def square (G : Probe AllMode) (x : Fock AllMode) : ℝ := expect (G.product G).op x

theorem square_eq (G : Probe AllMode) (x : Fock AllMode) :
    square G x = ‖G.env.mult x‖^2 := by
  rw [square,expect,← Probe.cross]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) (G.env.mult x)

theorem square_decomp (G : Probe AllMode) (x : Fock AllMode) :
    square G x = ‖G.op x‖^2 + ‖G.residual x‖^2 := by
  have he : ⟪G.op x,G.op x⟫_ℂ = ⟪x,G.op (G.op x)⟫_ℂ := G.symmetric.isSymmetric _ _
  have hr : (⟪G.op x,G.op x⟫_ℂ).re = ‖G.op x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) (G.op x)
  rw [Probe.residual_sq,Probe.deficiency,expect,ContinuousLinearMap.sub_apply,
    inner_sub_right,Complex.sub_re,ContinuousLinearMap.mul_apply,← he,hr,square,expect]
  ring

theorem op_square_le (G : Probe AllMode) (x : Fock AllMode) : ‖G.op x‖^2 ≤ square G x := by
  rw [square_decomp]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem square_mono {G F : Probe AllMode} (h : ∀ z, |G.value z| ≤ F.value z)
    (x : Fock AllMode) : square G x ≤ square F x := by
  refine Noise.ordered (F:=G.product G) (G:=F.product F) (fun z => ?_) x
  simpa only [sq_abs,sq,abs_mul_abs_self,Probe.product] using
    (pow_le_pow_left₀ (abs_nonneg _) (h z) 2)

theorem square_times (b : ℝ) (G : Probe AllMode) (x : Fock AllMode) :
    square (Noise.times b G) x = b^2 * square G x := by
  rw [square,square,← Noise.times_mean]
  exact congrArg (fun A => expect A x) (Probe.same (fun z => by
    simp only [Noise.times,Probe.product]; ring))

theorem square_lift {x : Fock AllMode} {G : Probe AllMode} {U : ℝ}
    (hx : ‖x‖ ≤ 1) (hU : 0 ≤ U)
    (h : ‖G.residual x‖^2 ≤ U * expect G.op x) :
    square G x ≤ 2 * (‖G.op x‖^2 + U^2) := by
  have hk : expect G.op x ≤ ‖G.op x‖ := (le_abs_self _).trans
    ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hx)))
  rw [square_decomp]
  nlinarith only [h.trans (mul_le_mul_of_nonneg_left hk hU),sq_nonneg (‖G.op x‖ - U),
    sq_nonneg ‖G.op x‖,sq_nonneg U]

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  {v : ℝ → E} {B : ℝ → E →L[ℂ] E} {R K : E →L[ℂ] E} {h : ℝ}

theorem square_rate (hk : IsSelfAdjoint K) (hc : Commute (B t) K)
    (hv : HasDerivAt v ((-Complex.I / (h:ℂ)) • K (v t)) t)
    (hB : HasDerivAt B R t) :
    ∃ g : ℝ, HasDerivAt (fun s => ‖B s (v s)‖ ^ 2) g t ∧
      |g| ≤ 2 * ‖B t (v t)‖ * ‖R (v t)‖ := by
  have he (y : E) := ((ContinuousLinearMap.apply ℂ E y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hB
  have hd := strong_apply (B:=B) (R:=R) hv he (C:=‖B t‖ + 1)
    (hB.continuousAt.norm.eventually (ge_mem_nhds (lt_add_one _)))
  have hcomm : B t (K (v t)) = K (B t (v t)) :=
    congrArg (fun A : E →L[ℂ] E => A (v t)) hc.eq
  rw [map_smul,hcomm] at hd
  let x := B t (v t)
  let y := R (v t)
  refine ⟨(⟪y,x⟫_ℂ + ⟪x,y⟫_ℂ).re,?_,?_⟩
  · have hz := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd.inner ℂ hd)
    have hh (z : E) : (⟪z,z⟫_ℂ).re = ‖z‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) z
    have hi (z : E) : ⟪K z,z⟫_ℂ = ⟪z,K z⟫_ℂ := hk.isSymmetric _ _
    simp only [Function.comp_def,Complex.reCLM_apply,hh] at hz
    apply hz.congr_deriv
    simp only [x,y,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      map_div₀,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg,hi]
    congr 1
    ring
  · refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    unfold x y
    exact (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans_eq (by ring)

end
#print axioms square_rate
#print axioms square_lift
#print axioms square_mono
#print axioms square_times
end ADM.Quantum.Osgood.Quadratic
