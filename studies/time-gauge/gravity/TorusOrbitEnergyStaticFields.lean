import TorusOrbitEnergyStaticFineMean

/-! # The affine translated inputs retain all physical Fourier bounds -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {m n k : ℕ} {f g h : ChartState → R}

open TorusAtlas (frame_apply)
variable (M : Margin u a e)

theorem fine_X (w : Window u a) (i j : I) :
    Fine s a 31 (fun d => u.X d i j) := by
  apply (X_uniform w i j).fine0.interpolate (n:=32) _ (by decide) (by decide)
  refine ⟨1,zero_le_one,fun d hd => ?_⟩
  dsimp only
  rw [pow_add,fineRadius_pow,one_mul,← sq (sizeTT d),sizeTT_sq,u.X_eq (w.inside _ hd)]
  exact (field_mass _ _ _).trans (by rw [← mass_frame]; exact le_add_of_nonneg_right (physicalMass_pos _))

theorem fine_K (w : Window u a) (i j : I) :
    Fine s a 31 (fun d => u.K d i j) := by
  apply (K_uniform w i j).fine0.interpolate (n:=32) _ (by decide) (by decide)
  refine ⟨1,zero_le_one,fun d hd => ?_⟩
  dsimp only
  rw [pow_add,fineRadius_pow,one_mul,← sq (sizeTT d),sizeTT_sq,u.K_eq (w.inside _ hd)]
  exact (field_mass _ _ _).trans (by rw [← mass_frame]; exact le_add_of_nonneg_left (physicalMass_pos _))

include M

theorem Margin.X_offset (hd : d ∈ domain s a) :
    u.X (offset e d) = TorusModuli.uniform e + (2:ℝ) • u.X d := by
  rw [u.X_eq (M.inside hd),u.X_eq (M.window.inside _ hd)]
  change frame ((e,0) + (2:ℝ) • d.2.1) = _
  rw [map_add,map_smul,frame_apply (e,0),map_zero,add_zero]

theorem Margin.K_offset (hd : d ∈ domain s a) :
    u.K (offset e d) = (2:ℝ) • u.K d := by
  rw [u.K_eq (M.inside hd),u.K_eq (M.window.inside _ hd)]
  exact map_smul frame _ _

theorem offset_X (i j : I) :
    Fine s a 31 (fun d => u.X (offset e d) i j - TorusModuli.uniform e i j) := by
  apply ((fine_X M.window i j).scale 2).congr
  intro d hd
  simp only [M.X_offset hd,Pi.add_apply,Pi.smul_apply,add_sub_cancel_left]

theorem offset_K (i j : I) :
    Fine s a 31 (fun d => u.K (offset e d) i j) :=
  ((fine_K M.window i j).scale 2).congr (fun d hd => by rw [M.K_offset hd]; rfl)

theorem offset_bare (i j : I) :
    Fine s a 31 (fun d => bareTensor u (offset e d) i j) := by
  simpa only [bareTensor,offset,Pi.smul_apply,neg_mul] using (offset_K M i j).exp (-2)

theorem offset_kind (k i j : I) :
    Fine s a 31 (fun d => firstKind chart (Quantum.g (u.core (offset e d))).q k i j) := by
  have hd (l i j : I) : Fine s a 31 (fun d => chart.d l (u.X (offset e d) i j)) := by
    apply ((offset_X M i j).d l).congr
    intro d _
    simp [TorusModuli.uniform]
  simp only [u.metric,kind_flat]
  unfold firstKind
  exact (Fine.const (half R)).mul (((hd i k j).add (hd j k i)).sub (hd k i j))

theorem offset_G (k i j : I) :
    Fine s a 31 (fun d => (Quantum.g (u.core (offset e d))).G k i j) := by
  change Fine _ _ _ (fun d => ∑ l, (Quantum.g (u.core (offset e d))).b k l *
    firstKind chart (Quantum.g (u.core (offset e d))).q l i j)
  exact Fine.sum _ fun l _ => ((core_b_uniform M.wide k l).offset M).fine0.mul
    (offset_kind M l i j)

#print axioms Margin.X_offset
#print axioms offset_K
#print axioms offset_G
end ADM.Quantum.Osgood
