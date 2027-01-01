import TorusQuadraticBridgeMatrix
import TorusQuadraticBridgeEnergy

/-! Integrated comparison of the full and the independent clock equations. -/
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

section Paths
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [CompleteSpace E] {h R : ℝ}
  {X Y : ℝ → E} {A B : ℝ → E →L[ℂ] E}

theorem overlap_rate (hh : 0 < h)
    (hx : HasDerivAt X ((-Complex.I / (h:ℂ)) • A t (X t)) t)
    (hy : HasDerivAt Y ((-Complex.I / (h:ℂ)) • B t (Y t)) t)
    (ha : IsSelfAdjoint (A t)) :
    HasDerivAt (fun s => (h:ℂ) * ⟪X s,Y s⟫_ℂ)
      (Complex.I * ⟪X t,(A t - B t) (Y t)⟫_ℂ) t := by
  refine ((hx.inner ℂ hy).const_mul (h:ℂ)).congr_deriv ?_
  have hs : ⟪A t (X t),Y t⟫_ℂ = ⟪X t,A t (Y t)⟫_ℂ := ha.isSymmetric _ _
  rw [inner_smul_left,inner_smul_right,hs,map_div₀,map_neg,Complex.conj_I,
    Complex.conj_ofReal,neg_neg,ContinuousLinearMap.sub_apply,inner_sub_right]
  have hh' : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp
  ring

/-- The bound is on a mixed matrix element, so the two paths may be
controlled by different moments. The initial vector need not have norm one. -/
theorem path_comparison (hh : 0 < h)
    (hx : ∀ s, HasDerivAt X ((-Complex.I / (h:ℂ)) • A s (X s)) s)
    (hy : ∀ s, HasDerivAt Y ((-Complex.I / (h:ℂ)) • B s (Y s)) s)
    (ha : ∀ s, IsSelfAdjoint (A s))
    (hb : ∀ s, |s| ≤ a → ‖⟪X s,(A s - B s) (Y s)⟫_ℂ‖ ≤ R)
    (h0 : X 0 = Y 0) (ht : |t| ≤ a) (hn : ‖X t‖ = ‖X 0‖) (hm : ‖Y t‖ = ‖X 0‖) :
    h * ‖X t - Y t‖^2 ≤ 2 * R * |t| := by
  have hv : 0 ≤ a := (abs_nonneg _).trans ht
  have hq := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (overlap_rate (A:=A) (B:=B) hh (hx r) (hy r) (ha r)).hasDerivWithinAt)
    (fun r hr => by rw [norm_mul,Complex.norm_I,one_mul]; exact hb r (abs_le.mpr hr))
    (convex_Icc (-a) a) (show (0:ℝ) ∈ Icc (-a) a from ⟨neg_nonpos.mpr hv,hv⟩)
    (show t ∈ Icc (-a) a from abs_le.mp ht)
  rw [sub_zero,Real.norm_eq_abs,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hh.le,
    ← h0] at hq
  have h1 : ‖X 0‖^2 - (⟪X t,Y t⟫_ℂ).re ≤ ‖⟪X t,Y t⟫_ℂ - ⟪X 0,X 0⟫_ℂ‖ := by
    have hh0 : (⟪X 0,X 0⟫_ℂ).re = ‖X 0‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) (X 0)
    rw [← hh0,norm_sub_rev,← Complex.sub_re]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  rw [norm_sub_sq (𝕜:=ℂ),hn,hm,RCLike.re_to_complex]
  linarith only [(mul_le_mul_of_nonneg_left h1 hh.le).trans hq]
end Paths

theorem fock_start (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (x : ↥neutral) : fockPath β ρ w x 0 = x.val := by
  rw [fockPath,clockU,add_zero,TorusUnitary.Path.evolve_self]

theorem actual_norm (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (x : ↥neutral) (t : ℝ) : ‖fockPath β ρ w x t‖ = ‖x‖ :=
  (clockU β ρ w t).norm_map x

theorem compare {x : ↥neutral} (hx : ‖x‖ ≤ 1) (ht : |t| ≤ a) {R : ℝ}
    (hb : ∀ r, |r| ≤ a → ‖⟪fockPath β ρ w x r,
      ((clockK β ρ w r).op - (driver β ρ w S l r).op) (state β ρ w S l x r)⟫_ℂ‖ ≤ R) :
    β.hbar * ‖clockU β ρ w t x - flow β ρ w S l t x‖^2 ≤ 2 * R * |t| := by
  change β.hbar * ‖fockPath β ρ w x t - state β ρ w S l x t‖^2 ≤ _
  exact path_comparison (X:=fockPath β ρ w x) (Y:=state β ρ w S l x) (A:=fun r => (clockK β ρ w r).op)
    (B:=fun r => (driver β ρ w S l r).op) β.hbar_pos
    (fockPath_deriv β ρ w hx) (state_deriv β ρ w S l hx)
    (fun r => (clockK β ρ w r).symmetric) hb
    ((fock_start β ρ w x).trans (state_start β ρ w S l x).symm) ht
    ((actual_norm β ρ w x t).trans (actual_norm β ρ w x 0).symm)
    ((state_norm β ρ w S l x t).trans (actual_norm β ρ w x 0).symm)

#print axioms path_comparison
#print axioms compare
end ADM.Quantum.Osgood.Quadratic
