import TorusQuadraticTwoPointEnergy

/-! # Comparison with the regulated finite reference launched at the same time -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.TwoPoint
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral Space End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Noise (meter)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L r p : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S A : Finset Site} {l : ℝ}
  {x : ↥neutral}

/-- The shifted regulated trajectory spends a uniformly bounded second
moment. The reference inlet at time zero may depend on every parameter. -/
theorem second (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ K > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ L p : ℝ, 1 ≤ L → 0 < p → p ≤ 1 → β.hbar * L ≤ p^18 →
      ∀ x : ↥neutral, ‖x‖ ≤ 1 → ∀ r, |r| ≤ a → square (meter β ρ w r) x.val ≤ p^36 →
      ∀ t, |t| ≤ a → square (cost β ρ w (modes L) (p^2) t)
        (between (reference β ρ w L p) r t x).val ≤ K*p^36 := by
  obtain ⟨B,hB,hg⟩ := cost_growth w ρ
  refine ⟨2*B,by positivity,?_⟩
  intro β hm L p hL hp hu hb x hx r hr h₀ t ht
  let z := (reference β ρ w L p r).symm x
  have hz : ‖z‖ ≤ 1 := ((reference β ρ w L p r).symm.norm_map _).trans_le hx
  have he : state β ρ w (modes L) (p^2) z r = x.val :=
    congrArg Subtype.val ((reference β ρ w L p r).apply_symm_apply x)
  have hc : square (cost β ρ w (modes L) (p^2) r) x.val ≤ p^36 := by
    refine le_trans ?_ h₀
    refine square_mono (fun v => ?_) _
    rw [cost_value,Noise.meter_value]
    exact (cut_bounds L (Noise.point_mem β ρ w hr v) (sq_nonneg p)
      (pow_le_one₀ hp.le hu)).1
  have hu' := hg β hm (modes L) L (p^2) hL (fun i hi => (modes_iff i L).mp hi)
    (sq_nonneg p) (pow_le_one₀ hp.le hu) z hz r hr t ht
  rw [he] at hu'
  have hm' := (pow_le_pow_left₀ (mul_nonneg β.hbar_pos.le (zero_le_one.trans hL)) hb 2).trans_eq
    (show (p^18)^2 = p^36 by rw [← pow_mul])
  exact hu'.trans ((mul_le_mul_of_nonneg_left (add_le_add hc hm') hB.le).trans_eq (by ring))

/-- An estimate shared by the nonlinear and clipped quadratic equations.
Both launch the input at r. All moments on the left trajectory are first
moments, while the regulated reference supplies the second moments. -/
theorem compare (w : Window u a) (ρ : TorusQuantum.Width)
    (U : ScaleTT.Frame → ℝ → ↥neutral ≃ₗᵢ[ℂ] ↥neutral)
    (F : ScaleTT.Frame → ℝ → Detector)
    (hd : ∀ β : ScaleTT.Frame, ∀ y : ↥neutral, ‖y‖ ≤ 1 → ∀ t,
      HasDerivAt (fun q => (U β q y).val)
        ((-Complex.I / (β.hbar:ℂ)) • (F β t).op (U β t y).val) t)
    (hg : ∃ H > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ y : ↥neutral, ‖y‖ ≤ 1 → ∀ r, |r| ≤ a → ∀ t, |t| ≤ a →
      expect (meter β ρ w t).op (U β t y).val ≤ H * expect (meter β ρ w r).op (U β r y).val)
    (he : ∃ C > (0:ℝ), ∀ (β : ScaleTT.Frame) (L p t : ℝ),
      0 ≤ p → p ≤ 1 → exp (-L) ≤ p^19 → |t| ≤ a → ∀ x y : Fock AllMode,
      p^17 * ‖⟪x,((F β t).op - (driver β ρ w (modes L) (p^2) t).op) y⟫_ℂ‖ ≤
        C * (p^18 * expect (meter β ρ w t).op x +
          2 * square (cost β ρ w (modes L) (p^2) t) y +
          p^36 * (‖x‖^2 + (1+2*(tailBound s a)^2) * ‖y‖^2))) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ L p : ℝ, 1 ≤ L → 0 < p → p ≤ 1 → exp (-L) ≤ p^19 → β.hbar * L ≤ p^18 →
      ∀ x : ↥neutral, ‖x‖ ≤ 1 → ∀ r, |r| ≤ a → square (meter β ρ w r) x.val ≤ p^36 →
      ∀ t, |t| ≤ a → β.hbar * ‖between (U β) r t x - between (reference β ρ w L p) r t x‖^2 ≤
        C * |t-r| * p^19 := by
  obtain ⟨H,hH,hg⟩ := hg
  obtain ⟨C,hC,he⟩ := he
  obtain ⟨K,hK,hs⟩ := second w ρ
  let D := C*(H+2*K+2+2*(tailBound s a)^2)
  refine ⟨2*D,by unfold D; positivity,?_⟩
  intro β hm L p hL hp hu htail hb x hx r hr h₀ t ht
  let R := reference β ρ w L p
  let X (v : ℝ) := (between (U β) r v x).val
  let Y (v : ℝ) := (between R r v x).val
  let G := driver β ρ w (modes L) (p^2)
  have hX (v) : ‖X v‖ = ‖x‖ := (between (U β) r v).norm_map _
  have hY (v) : ‖Y v‖ = ‖x‖ := (between R r v).norm_map _
  have hx' := ((U β r).symm.norm_map x).trans_le hx
  have hy' := ((R r).symm.norm_map x).trans_le hx
  have hz : X r = Y r := by simp only [X,Y,between_start]
  have hh (v) (hv : |v| ≤ a) :
      ‖⟪X v,((F β v).op - (G v).op) (Y v)⟫_ℂ‖ ≤ D*p^19 := by
    have hg' := hg β hm _ hx' r hr v hv
    rw [LinearIsometryEquiv.apply_symm_apply] at hg'
    have hm' : expect (meter β ρ w v).op (X v) ≤ H*p^18 :=
      hg'.trans (mul_le_mul_of_nonneg_left (mean_le hx h₀) hH.le)
    have hs' := hs β hm L p hL hp hu hb x hx r hr h₀ v hv
    have hxv : ‖X v‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ((hX v).trans_le hx)
    have hyv : ‖Y v‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ((hY v).trans_le hx)
    apply le_of_mul_le_mul_left _ (pow_pos hp 17)
    refine (he β L p v hp.le hu htail hv (X v) (Y v)).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hm' (pow_nonneg hp.le 18))
      (mul_le_mul_of_nonneg_left hs' (show (0:ℝ) ≤ 2 by norm_num)))
      (mul_le_mul_of_nonneg_left (add_le_add hxv
        (mul_le_mul_of_nonneg_left hyv (by positivity)))
        (pow_nonneg hp.le 36))) hC.le).trans_eq ?_
    unfold D
    ring
  refine (path_comparison (X:=X) (Y:=Y) (A:=fun v => (F β v).op) (B:=fun v => (G v).op)
    β.hbar_pos (hd β _ hx') (state_deriv β ρ w (modes L) (p^2) hy')
    (fun v => (F β v).symmetric) hh hr hz ht ((hX t).trans (hX r).symm)
    ((hY t).trans (hX r).symm)).trans_eq ?_
  ring

#print axioms second
#print axioms compare
end ADM.Quantum.Osgood.Quadratic.TwoPoint
