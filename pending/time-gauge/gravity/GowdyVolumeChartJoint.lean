import GowdyVolumeChartBase

/-! # Linear, continuous local traces and their covariance

The time arguments are never identified modulo a lattice. Multiplication by
a linear phase moves both readouts by exactly the same volume translation. -/

noncomputable section
namespace ADM.Gowdy.VolumeChart
open Filter History MeasureTheory Set VolumeProp VolumeTrace VolumeFlow VolumeCurrent
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable {A : Model E}

def fMap (A : Model E) (R a b c : ℝ) : Kin E →L[ℂ] E :=
  (Real.sqrt α : ℂ) • ((T R c).comp
    ((history A).U a b).toLinearIsometry.toContinuousLinearMap)

def gMap (G : Factor A F) (R a b c : ℝ) : Kin E →L[ℂ] F :=
  (G.B b).comp ((T R c).comp ((history A).U a b).toLinearIsometry.toContinuousLinearMap)

theorem fMap_apply (A : Model E) (R a b c : ℝ) (x : Kin E) :
    fMap A R a b c x = f A R a x b c := rfl

theorem gMap_apply (G : Factor A F) (R a b c : ℝ) (z : Kin E) :
    gMap G R a b c z = g G R a z b c := rfl

private theorem trace_joint (A : Model E) (R : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ × Kin E =>
      T R p.2.2.1 ((history A).U p.1 p.2.1 p.2.2.2)) := by
  have hf : Continuous (fun p : ℝ × ℝ × ℝ × Kin E => (p.1,p.2.1,p.2.2.2)) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.snd)
  have h := (T_joint (E := E) R).comp ((show Continuous
    (fun p : ℝ × ℝ × ℝ × Kin E => p.2.2.1) from
      continuous_snd.snd.fst).prodMk ((history A).joint.comp hf))
  simp only [Function.comp_def] at h
  exact h

theorem f_joint (A : Model E) (R : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ × Kin E => f A R p.1 p.2.2.2 p.2.1 p.2.2.1) :=
  (trace_joint A R).const_smul (Real.sqrt α : ℂ)

theorem g_joint (G : Factor A F) (R : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ × Kin E => g G R p.1 p.2.2.2 p.2.1 p.2.2.1) := by
  have h : Continuous (fun p : ℝ × ℝ × ℝ × Kin E => p.2.1) := continuous_snd.fst
  exact (G.cont.comp h).clm_apply (trace_joint A R)

theorem f_launch (A : Model E) (R a d : ℝ) (x : Kin E) (b c : ℝ) :
    f A R d ((history A).U a d x) b c = f A R a x b c := by
  rw [f,f,(history A).comp]

theorem g_launch (G : Factor A F) (R a d : ℝ) (z : Kin E) (b c : ℝ) :
    g G R d ((history A).U a d z) b c = g G R a z b c := by
  rw [g,g,(history A).comp]

theorem f_band (A : Model E) {R S : ℝ} {x : Kin E} (hx : Band R x) (hy : Band S x)
    (a b c : ℝ) : f A R a x b c = f A S a x b c := by
  rw [f,f,T_eq (band_preserved A a b hx) (band_preserved A a b hy)]

theorem g_band (G : Factor A F) {R S : ℝ} {z : Kin E} (hx : Band R z) (hy : Band S z)
    (a b c : ℝ) : g G R a z b c = g G S a z b c := by
  rw [g,g,T_eq (band_preserved A a b hx) (band_preserved A a b hy)]

theorem U_modulate (A : Model E) (a b d : ℝ) (x : Kin E) :
    (history A).U a b (ArealFree.W 0 d x) = ArealFree.W 0 d ((history A).U a b x) := by
  change total A a b (ArealFree.W 0 d x) = ArealFree.W 0 d (total A a b x)
  apply Lp.ext
  filter_upwards [total_ae A a b (ArealFree.W 0 d x),ArealFree.W_ae 0 d x,
    ArealFree.W_ae 0 d (total A a b x),total_ae A a b x] with k h₁ h₂ h₃ h₄
  rw [h₁,h₃,zero_div,sub_zero,h₂,zero_div,sub_zero,h₄,map_smul,smul_comm]

theorem f_modulate (A : Model E) (R a b c d : ℝ) (x : Kin E) :
    f A R a (ArealFree.W 0 d x) b c = f A R a x b (c-d) := by
  rw [f,f,U_modulate,T_modulate]

theorem g_modulate (G : Factor A F) (R a b c d : ℝ) (z : Kin E) :
    g G R a (ArealFree.W 0 d z) b c = g G R a z b (c-d) := by
  rw [g,g,U_modulate,T_modulate]

#print axioms fMap
#print axioms gMap
#print axioms fMap_apply
#print axioms gMap_apply
#print axioms f_joint
#print axioms g_joint
#print axioms f_launch
#print axioms g_launch
#print axioms f_band
#print axioms g_band
#print axioms U_modulate
#print axioms f_modulate
#print axioms g_modulate

end ADM.Gowdy.VolumeChart
