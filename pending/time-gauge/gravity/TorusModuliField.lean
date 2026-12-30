import TorusModuliBasis

/-! # Joint homogeneous and nonzero Fourier data -/
noncomputable section
namespace ADM.Quantum.TorusModuli
open TorusSpace Wheeler Filter LatticeLift
open LatticeCharge (Site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeChart (extend Modes Shape)
open LatticeReduced (coordinates coordinate_pair)

abbrev Coord (S : Finset Site) := Hom × LatticeChart.Coord S
abbrev Input (S : Finset Site) := ℝ × Coord S × Coord S

variable {S : Finset Site}

def field (x : Coord S) : Tensor R := uniform x.1 + LatticeChart.field x.2

def coordPair (p x : Coord S) : ℝ :=
  (∑ i, p.1 i * x.1 i) + coordinates S (extend p.2) (extend x.2)

def lengthAngle (S : Finset Site) : Input S →L[ℝ] ℝ := ContinuousLinearMap.fst _ _ _

def xAngle (S : Finset Site) : Input S →L[ℝ] Coord S :=
  (ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _)

def pAngle (S : Finset Site) : Input S →L[ℝ] Coord S :=
  (ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _)

def homAngle (S : Finset Site) : Coord S →L[ℝ] Hom := ContinuousLinearMap.fst _ _ _

def waveAngle (S : Finset Site) : Coord S →L[ℝ] LatticeChart.Coord S :=
  ContinuousLinearMap.snd _ _ _

def waves (S : Finset Site) : Input S →L[ℝ] LatticeChart.Input S :=
  (lengthAngle S).prod (((waveAngle S).comp (xAngle S)).prod ((waveAngle S).comp (pAngle S)))

theorem waves_apply (d : Input S) : waves S d = (d.1,d.2.1.2,d.2.2.2) := rfl

def moment (d : Input S) := LatticeChart.moment (waves S d)

theorem field_trig (x : Coord S) : Transverse (field x) :=
  (uniform_probe x.1).tt.add (LatticeChart.field_trig x.2)

theorem field_add (x y : Coord S) : field (x + y) = field x + field y := by
  simp only [field,Prod.fst_add,Prod.snd_add,uniform_add,LatticeChart.field_add]
  abel

theorem field_scale (x : Coord S) (r : ℝ) : field (r • x) = r • field x := by
  simp only [field,Prod.smul_fst,Prod.smul_snd,uniform_scale,LatticeChart.field_scale,smul_add]

@[simp] theorem field_zero : field (0 : Coord S) = 0 := by
  simpa only [zero_smul] using field_scale (0 : Coord S) 0

@[simp] theorem field_wave (x : LatticeChart.Coord S) : field (0,x) = LatticeChart.field x := by
  rw [field,uniform_zero,zero_add]

@[simp] theorem field_hom (x : Hom) : field ((x,0) : Coord S) = uniform x := by
  rw [field,LatticeChart.field_zero,add_zero]

theorem field_pair (p x : Coord S) : avg (pair (field p) (field x)) = coordPair p x := by
  rw [field,field,add_pair,pair_add,pair_add,map_add,map_add,map_add,uniform_pair,
    (uniform_probe p.1).field_zero,pair_comm (LatticeChart.field p.2) (uniform x.1),
    (uniform_probe x.1).field_zero,add_zero,zero_add]
  exact congrArg (_ + ·) (coordinate_pair _ _ _)

/-- Constant metric entries have zero derivative. Constant momenta pair
with total derivatives, whose integrals vanish on the torus. -/
theorem field_flux (x p : Coord S) (j : I) :
    avg (flux (field x) (field p) j) =
      LatticeCharge.charge S (extend x.2) (extend p.2) j := by
  have left (P : Tensor R) : avg (flux (uniform x.1) P j) = 0 := by
    rw [flux_mean]
    simp [pair,dT,(uniform_probe x.1).constant]
  have right (q : Tensor R) : avg (flux q (uniform p.1) j) = 0 := by
    rw [flux_mean]
    simp only [pair,dT,uniform,smul_mul_assoc,one_mul,map_sum,map_smul,stokes,
      smul_zero,Finset.sum_const_zero]
  rw [field,field,flux_left,map_add,left,zero_add,flux_right,map_add,right,zero_add]
  exact charge_mean _ _ _ _

theorem field_flux_cut {Z : Tensor R} (hz : LatticeChart.Complement Z)
    (x : Coord S) (j : I) : avg (flux (field x) Z j) = 0 := by
  rw [field,flux_left,map_add,hz.mean_zero,add_zero,flux_mean]
  simp [pair,dT,(uniform_probe x.1).constant]

def signal (x : Coord S) : Coord S := (fun i => Real.sin (x.1 i), LatticeChart.signal x.2)

theorem angular_shape (l : Input S →L[ℝ] Coord S) :
    Shape (fun d => field (signal (l d))) := by
  refine ⟨fun _ => field_trig _,fun i j => ?_⟩
  simp only [field,Pi.add_apply]
  apply Modes.add
  · simp only [uniform_sum,Finset.sum_apply,Pi.smul_apply]
    apply Modes.fin
    intro k
    exact .wave ((ContinuousLinearMap.proj k : Hom →L[ℝ] ℝ).comp ((homAngle S).comp l))
      ((uniform_probe _).tt.trig i j)
  · simp only [LatticeChart.field_sum]
    apply Modes.fin
    intro k
    have h (b : Fin 2) := Modes.wave ((LatticeChart.channel k b).comp ((waveAngle S).comp l))
      (LatticeChart.vector_trig (LatticeCharge.idx k.val b) i j)
    exact (h 0).add (h 1)

#print axioms field_pair
#print axioms field_flux
#print axioms angular_shape
end ADM.Quantum.TorusModuli
