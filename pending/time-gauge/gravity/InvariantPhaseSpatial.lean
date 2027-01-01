import InvariantPhaseWaves

/-! # Joint spatial kernel before imposing the normal constraint

The first variation vanishes for any spatial shift evaluated at a
configuration. This includes the inverse-metric shift of the normal bracket.
-/
noncomputable section
namespace ADM.Quantum.InvariantPhase
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 850000
open HJ

variable {a da : L}

theorem flow_zero (z : Q) (X : Vec R) (h : Slope a da)
    (hd : ∀ i, chart.d i (region.read z a) = region.read z da * chart.d i (phi z)) :
    pairing (region.mom z (metric.v*a)) (pack (Symbol.v (g z) (phi z) X)) = 0 := by
  have he : chart.dir X (region.read z a) = region.read z da * chart.dir X (phi z) := by
    simp only [Electric.Chart.dir,hd,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [weighted_mom z h,pairing_pack,Symbol.test,contract]
  change integral.avg (region.read z a*(g z).dv ((g z).shiftT X) +
    (g z).v*region.read z da*chart.dir X (phi z)) = 0
  rw [Metric.vol_rate,map_add,smear_density chart X integral (g z).v (region.read z a),he,
    show (g z).v*region.read z da*chart.dir X (phi z) =
      region.read z da*chart.dir X (phi z)*(g z).v by ring,neg_add_cancel]

/-- Lie action at every configuration, including field-dependent shifts. -/
def Spatial (σ : region.calculus.Shift) : Prop :=
  ∀ z : Q, ∃ X : Vec R, σ.X z = pack (Symbol.v (g z) (phi z) X)

theorem shift_zero {σ : region.calculus.Shift} (hs : Spatial σ) (h : Slope a da)
    (hd : ∀ z : Q, ∀ i, chart.d i (region.read z a) = region.read z da * chart.d i (phi z))
    (z : Q) : region.calculus.value z (σ.S (metric.v*a)) = 0 := by
  obtain ⟨X,hX⟩ := hs z
  rw [σ.value,hX]
  exact flow_zero z X h (hd z)

theorem spatial_square {σ : region.calculus.Shift} (hs : Spatial σ) (h : Slope a da)
    (hd : ∀ z : Q, ∀ i, chart.d i (region.read z a) = region.read z da * chart.d i (phi z)) :
    Calculus.D σ (square a) = 0 := by
  apply Subtype.ext
  funext z
  rw [square,atom,Positivity.atom,mult_wave,Calculus.D_wave]
  change -Complex.I * Domain.amp _ _ _ z = 0
  simp [Domain.amp,shift_zero hs h hd z]

theorem spatial_W {σ : region.calculus.Shift} (hs : Spatial σ) (n : ℕ) :
    Calculus.D σ (W n) = 0 := by
  rw [W,map_add,spatial_square hs (slope_Cn n) (gradient_Cn n),
    spatial_square hs (slope_Sn n) (gradient_Sn n),add_zero]

theorem D_W (X : Vec R) (n : ℕ) : D X (W n) = 0 :=
  spatial_W (σ := tangent X) (fun z => ⟨X,tangent_X X z⟩) n

theorem S_W (N M : R) (n : ℕ) : S N M (W n) = 0 :=
  spatial_W (σ := deform N M) (fun z => ⟨_,deform_X N M z⟩) n

theorem D_trial (X : Vec R) (n : ℕ) : D X (trial n) = 0 := by
  rw [trial,LinearMap.map_smul_of_tower,map_sub,D_W,D_W,sub_zero,smul_zero]

theorem S_trial (N M : R) (n : ℕ) : S N M (trial n) = 0 := by
  rw [trial,LinearMap.map_smul_of_tower,map_sub,S_W,S_W,sub_zero,smul_zero]

#print axioms flow_zero
#print axioms shift_zero
#print axioms spatial_square
#print axioms spatial_W
#print axioms D_W
#print axioms S_W
#print axioms D_trial
#print axioms S_trial
end ADM.Quantum.InvariantPhase
