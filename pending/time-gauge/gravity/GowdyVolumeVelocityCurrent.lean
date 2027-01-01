import GowdyVolumeVelocityFlow

/-! # Strong evolution of bounded probes for all physical inputs -/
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

/-- The integrated identity is closed under norm limits of inputs. -/
theorem integrated (hd : ∀ t, HasDerivAt f (g t) t) (x : Kin E) (a b : ℝ) :
    (∫ t in a..b, observe G (weight G g * speed G) t x) =
      observe G (weight G f) b x - observe G (weight G f) a x := by
  let B := weight G g * speed G
  have hc : Continuous (Function.uncurry fun y t => observe G B t y) :=
    by
      have hs : Continuous (fun z : Kin E × ℝ => (z.2,z.1)) := continuous_snd.prodMk continuous_fst
      have h := (observe_joint G B).comp hs
      exact h
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc a b
  have hh (t : ℝ) : Continuous (fun y => observe G (weight G f) t y) :=
    by
      have hs : Continuous (fun y : Kin E => (t,y)) := continuous_const.prodMk continuous_id
      have h := (observe_joint G (weight G f)).comp hs
      exact h
  refine congrFun (Continuous.ext_on (VolumeOperator.dense_domain (E := E)) hi
    ((hh b).sub (hh a)) ?_) x
  intro y hy
  obtain ⟨z,hz⟩ := VolumeOperator.domain_iff.mp hy
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => heisenberg_domain G hz hd t) ((observe_cont G B y).intervalIntegrable _ _)

/-- No derivative, energy moment, or support hypothesis on the initial state. -/
theorem heisenberg (hd : ∀ t, HasDerivAt f (g t) t) (x : Kin E) (a : ℝ) :
    HasDerivAt (fun t => observe G (weight G f) t x)
      (observe G (weight G g * speed G) a x) a := by
  have h := observe_cont G (weight G g * speed G) x
  have hi := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 a)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  refine (hi.add_const (observe G (weight G f) 0 x)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun t => by
    simpa only [sub_add_cancel] using
      (congrArg (· + observe G (weight G f) 0 x) (integrated G hd x 0 t)).symm

theorem current (hd : ∀ t, HasDerivAt f (g t) t) (x y : Kin E) (a : ℝ) :
    HasDerivAt (fun t => ⟪frame G t x,weight G f (frame G t y)⟫_ℂ)
      ⟪frame G a x,weight G g (speed G (frame G a y))⟫_ℂ a := by
  have h := (hasDerivAt_const a x).inner ℂ (heisenberg G hd y a)
  have he (B : Data G →L[ℂ] Data G) (t : ℝ) :
      ⟪x,observe G B t y⟫_ℂ = ⟪frame G t x,B (frame G t y)⟫_ℂ := by
    rw [← (frame G t).inner_map_map,observe,LinearIsometryEquiv.apply_symm_apply]
  simp only [inner_zero_left,add_zero,he] at h
  exact h

#print axioms integrated
#print axioms heisenberg
#print axioms current

end ADM.Gowdy.VolumeVelocity
