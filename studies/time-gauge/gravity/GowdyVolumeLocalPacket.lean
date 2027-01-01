import GowdyVolumeLocalBase

/-! # The local equations on every regular current packet -/

noncomputable section
namespace ADM.Gowdy.VolumeLocal
open Filter Set MeasureTheory History
open VolumeProp VolumeFlow VolumeTrace VolumeCurrent VolumeChart VolumeUnitary
open VolumeLocalClosed (HasLocal)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {A : Model E}
  (G : Factor A F)
  {z x w : Kin E} {R : ℝ}

theorem second_pair (R c b : ℝ) (x z w : Kin E) :
    (pair G R w x c b).ofLp.2 =
      (Real.sqrt α : ℂ)⁻¹ • G.B b (pair G R x z c b).ofLp.1 := by
  have hr : (Real.sqrt α : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr α_pos).ne'
  change G.B b (T R c ((history A).U 0 b x)) =
    (Real.sqrt α : ℂ)⁻¹ • G.B b (f A R 0 x b c)
  rw [f,map_smul,inv_smul_smul₀ hr]

theorem rate_pair (R c b : ℝ) (hz : TimesK z x) (hw : TimesK x w) :
    HasDerivAt (fun t => (pair G R x z c t).ofLp.1)
      (rate G b (pair G R x z c b) (pair G R w x c b)) b := by
  have hd := f_area G R 0 b c hz hw
  rw [smul_sub,smul_smul (-Complex.I) (α : ℂ),neg_mul,
    neg_smul (Complex.I*(α : ℂ)),sub_neg_eq_add] at hd
  exact hd

theorem primitive_pair (R c : ℝ) (hz : TimesK z x) (hw : TimesK x w) :
    HasLocal (fun t => (pair G R x z c t).ofLp.1)
      (fun b => rate G b (pair G R x z c b) (pair G R w x c b)) := by
  have hi := rate_cont G (pair_continuous G R x z c) (pair_continuous G R w x c)
  refine ⟨hi.intervalIntegrable,_,(first E F).continuous.comp (pair_continuous G R x z c),
    EventuallyEq.rfl,fun a b => ?_⟩
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => rate_pair G R c t hz hw) (hi.intervalIntegrable a b)).symm

theorem test_band (c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x) (hw : TimesK x w)
    (hb : Band R z) (hx : Band R x) :
    Local G (frame G c x) (frame G c w) := by
  have hbw : Band R w := by
    filter_upwards [hx,hw] with k hk he hk'
    rw [← he,hk hk',smul_zero]
  have h₁ := chart_ae G c hR hz hx hb
  have h₂ := chart_ae G c hR hw hbw hx
  unfold Local
  rw [frame_val,frame_val]
  constructor
  · filter_upwards [h₁,h₂] with b ha hb'
    rw [ha,hb']
    exact second_pair G R c b x z w
  apply (primitive_pair G R c hz hw).congr
  · filter_upwards [h₁] with b he
    rw [he]
  filter_upwards [h₁,h₂] with b ha hb'
  rw [ha,hb']

#print axioms second_pair
#print axioms rate_pair
#print axioms primitive_pair
#print axioms test_band

end ADM.Gowdy.VolumeLocal
