import GowdyVolumeVelocityBase

/-! # A strong Heisenberg equation on the solution domain -/
noncomputable section
namespace ADM.Gowdy.VolumeVelocity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent VolumeUnitary ArealWindow
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F)
open VolumeLocal VolumeLocalClosed VolumeMult VolumeBlock
open scoped BoundedContinuousFunction
variable {X Y U V : Data G} {f g : ℝ →ᵇ ℂ}

theorem frame_joint :
    Continuous (fun z : ℝ × Kin E => frame G z.1 z.2) := by
  have h := (frame G 0).continuous.comp ((byVolume (E := E)).joint.comp
    (continuous_const.prodMk (continuous_id (X := ℝ × Kin E)) :
      Continuous (fun z => ((0 : ℝ),z))))
  exact h.congr fun z => frame_covariant G 0 z.1 z.2

theorem unframe_joint :
    Continuous (fun z : ℝ × Data G => (frame G z.1).symm z.2) := by
  have h : Continuous (fun z : ℝ × Data G => (z.1, (0:ℝ), (frame G 0).symm z.2)) :=
    continuous_fst.prodMk (continuous_const.prodMk ((frame G 0).symm.continuous.comp continuous_snd))
  refine (byVolume.joint.comp h).congr fun z => ?_
  apply (frame G z.1).injective
  rw [Function.comp_apply,frame_covariant G z.1 0,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- Observable in the fixed solution space when the clock reads t. -/
def observe (B : Data G →L[ℂ] Data G) (t : ℝ) (x : Kin E) : Kin E :=
  (frame G t).symm (B (frame G t x))

theorem observe_joint (B : Data G →L[ℂ] Data G) :
    Continuous (fun z : ℝ × Kin E => observe G B z.1 z.2) :=
  by
    have h := (unframe_joint G).comp ((continuous_fst (X := ℝ) (Y := Kin E)).prodMk (B.continuous.comp (frame_joint G)))
    exact h

theorem observe_cont (B : Data G →L[ℂ] Data G) (x : Kin E) :
    Continuous (fun t => observe G B t x) :=
  by
    have h := (observe_joint G B).comp ((continuous_id (X := ℝ)).prodMk (continuous_const (y := x)))
    exact h

private theorem unframe_deriv {w : ℝ → Data G} {u : Data G} {a : ℝ}
    (hw : HasDerivAt w u a) (hy : Local G (w a) Y) :
    HasDerivAt (fun t => (frame G t).symm (w t))
      ((frame G a).symm (u - (-Complex.I) • Y)) a := by
  have hd := (VolumeLocal.move_iff G a).mp hy
  have h := hasDerivAt_iff_tendsto_slope.mp (hw.sub hd)
  have ht : Tendsto (fun t => (t,slope (fun s => w s - move G a s (w a)) a t))
      (𝓝[≠] a) (𝓝 (a,u - (-Complex.I) • Y)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds h
  rw [hasDerivAt_iff_tendsto_slope]
  refine (((unframe_joint G).tendsto _).comp ht).congr fun t => ?_
  change (frame G t).symm (slope (fun s => w s - move G a s (w a)) a t) = _
  have hm : (frame G t).symm (move G a t (w a)) = (frame G a).symm (w a) :=
    (frame G t).symm_apply_apply _
  simp only [slope_def_module,move_self,sub_self,sub_zero,
    ← Complex.coe_smul (t-a)⁻¹, map_smul,map_sub,hm]

theorem heisenberg_domain {x y : Kin E} (hx : TimesK x y)
    (hd : ∀ t, HasDerivAt f (g t) t) (a : ℝ) :
    HasDerivAt (fun t => observe G (weight G f) t x)
      (observe G (weight G g * speed G) a x) a := by
  have h := VolumeFlow.compose (weight G f) (VolumeBlock.velocity (frame G)
    (frame_covariant G) a hx)
  have hs := commutator G ((VolumeLocal.frame_iff G a x y).mpr hx) hd
  have he := unframe_deriv G h hs
  rw [map_smul, smul_sub,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,
    one_smul,sub_sub_cancel] at he
  exact he

#print axioms frame_joint
#print axioms unframe_joint
#print axioms observe_joint
#print axioms observe_cont
#print axioms heisenberg_domain

end ADM.Gowdy.VolumeVelocity
