import TorusFluctFields

/-! # Removing the spatial cutoff from the commutator bound -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J B m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}

open AntiWick.Infinite (operator_distance)
open TorusAtlas.Clip (uniform_sections)

theorem limit_form {X : Finset Site → Probe AllMode} {Y : Probe AllMode}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ S in atTop, ∀ z, |(X S).value z - Y.value z| ≤ ε) :
    Tendsto (fun S => (X S).op) atTop (𝓝 Y.op) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h (ε/2) (half_pos hε)] with S hS
  rw [dist_eq_norm]
  exact (operator_distance _ _ _ _ _ _ hS).trans_lt (half_lt_self hε)

theorem limit_meter {G : ∀ S : Finset Site, Probe (Mode S)}
    (hg : ∀ S, Realizes β ρ w S t vacuumEnergy (G S)) (ht : |t| ≤ a) :
    Tendsto (fun S => (full β (G S)).op) atTop (𝓝 (meter β ρ w t).op) := by
  refine limit_form (X:=fun S => full β (G S)) fun ε hε => ?_
  filter_upwards [uniform_sections (s:=s) (a:=a) vacuumEnergy_smooth.continuous.continuousOn ε hε]
    with S hS z
  rw [full_value (hg S),meter_value]
  exact (Real.dist_eq _ _ ▸ hS _ (point_mem β ρ w ht z)).le

theorem limit_clock (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (t : ℝ) :
    Tendsto (fun S => (clockPart β ρ w S t).op) atTop (𝓝 (clockK β ρ w t).op) := by
  let r := TorusAtlas.Clip.time s a (s+t)
  have h : Tendsto (fun S => (clipFinite β ρ w S t).op) atTop (𝓝 (clipEnergy β ρ w t).op) := by
    refine limit_form (X:=fun S => (clipFinite β ρ w S t).toProbe) fun ε hε => ?_
    filter_upwards [TorusAtlas.Clip.section_limit β ρ w ε hε] with S hS z
    exact (hS β.unit r (TorusAtlas.Clip.time_mem w.pos s (s+t)) z).le
  change Tendsto (fun S => (times (-4/c) (clipFinite β ρ w S t).toProbe).op)
    atTop (𝓝 (times (-4/c) (clipEnergy β ρ w t).toProbe).op)
  simp only [times_op]
  exact tendsto_const_nhds.smul h

theorem bracket_estimate (ht : |t| ≤ a) (hw : ∀ i, β.width i = 1)
    (hj : ClipBound a J) (hb : Within u a B) (x : Fock AllMode) :
    |expect (bracket β.hbar (clockK β ρ w t).op (meter β ρ w t).op) x| ≤
      budget ρ J B * expect (meter β ρ w t).op x := by
  choose G hg using fun S => realize β ρ w S ht (smooth_energy s a)
  have hm := limit_meter hg ht
  have hk := limit_clock β ρ w t
  have hb' := (hk.mul hm).sub (hm.mul hk)
  have h1 := hb'.const_smul (Complex.I / (β.hbar:ℂ))
  have hc : Continuous (fun A : Fock AllMode →L[ℂ] Fock AllMode => expect A x) := by
    unfold expect
    fun_prop
  exact le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp h1).abs
    ((hc.continuousAt.tendsto.comp hm).const_mul (budget ρ J B))
    (Eventually.of_forall fun S => section_estimate (hg S) ht hw hj hb x)

#print axioms limit_form
#print axioms limit_meter
#print axioms limit_clock
#print axioms bracket_estimate

end ADM.Quantum.Osgood.Noise
