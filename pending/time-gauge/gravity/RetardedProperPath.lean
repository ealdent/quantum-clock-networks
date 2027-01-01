import RetardedProperExpansion

/-! # Proper lapse on a curve of fixed scalar half-density -/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


def correction (z : Q) (f k : R) : ℝ :=
  avg (energy z (f*nu z) (k*nu z) - (1/16:ℝ) • (f*k*(g z).ric))

def degreeTwo (z : Q) (f k : R) : ℝ :=
  avg (quadratic z (f*nu z) (k*nu z) (phi z))

def degreeFour (z : Q) (f k : R) : ℝ :=
  avg (quartic z (f*nu z) (k*nu z) (phi z))

theorem fixed_nu (z : Q) (p : R) : nu (fixed z p) = nu z := by
  have e := nu_sigma (fixed z p)
  rw [fixed_sigma] at e
  calc
    _ = nu (fixed z p) * sigma z * nu z := by rw [mul_assoc,mul_comm (sigma z),nu_sigma,mul_one]
    _ = _ := by rw [e,one_mul]

theorem energy_left (z : Q) (r : ℝ) (a b : R) :
    energy z (r • a) b = r • energy z a b := by
  simp only [energy,Electric.Chart.dir,applyVec,grad,Derivation.map_smul,mul_smul_comm,smul_mul_assoc,
    ← Finset.smul_sum]

theorem energy_right (z : Q) (r : ℝ) (a b : R) :
    energy z a (r • b) = r • energy z a b := by
  simp only [energy,Electric.Chart.dir,Derivation.map_smul,mul_smul_comm,Finset.smul_sum]

theorem quadratic_scale (z : Q) (r : ℝ) (a b p : R) :
    quadratic z a b (r • p) = r^2 • quadratic z a b p := by
  unfold quadratic
  rw [energy_left,energy_right,energy_right,energy_right]
  apply eval_ext
  intro x
  simp only [map_smul,smul_eq_mul,map_sub,map_pow,map_mul,map_add]
  ring

theorem quartic_scale (z : Q) (r : ℝ) (a b p : R) :
    quartic z a b (r • p) = r^4 • quartic z a b p := by
  unfold quartic
  rw [energy_left,energy_right]
  apply eval_ext
  intro x
  simp only [map_smul,smul_eq_mul,map_pow,map_mul]
  ring

theorem zeroth_eq (z : Q) (f k : R) :
    avg (zeroth z (f*nu z) (k*nu z)) = correction z f k := by
  have e : f * nu z * (k * nu z) * ((g z).v * (g z).ric) = f*k*(g z).ric := by
    calc
      _ = f*k*(g z).ric * ((g z).v * nu z^2) := by ring
      _ = _ := by rw [nu_sq,(g z).volume,mul_one]
  rw [zeroth,e,correction]

private theorem geometric_core_fixed (z : Q) (a b p : R) :
    zeroth (fixed z p) a b + quadratic (fixed z p) a b (phi (fixed z p)) +
      quartic (fixed z p) a b (phi (fixed z p)) =
    zeroth z a b + quadratic z a b p + quartic z a b p := by
  have h : g (fixed z p) = g z := rfl
  have e : phi (fixed z p) = p := rfl
  simp only [zeroth,quadratic,quartic,energy,h,e]

theorem geometric_fixed (z : Q) (r : ℝ) (f k : R) :
    geometric (fixed z (r • phi z)) f k =
      correction z f k + r^2 * degreeTwo z f k + r^4 * degreeFour z f k := by
  rw [geometric_exact,fixed_nu]
  rw [geometric_core_fixed,quadratic_scale,quartic_scale,map_add,map_add,zeroth_eq,map_smul,map_smul]
  rfl

theorem geometric_zero (z : Q) (f k : R) :
    geometric (fixed z 0) f k = correction z f k := by
  simpa using geometric_fixed z 0 f k

theorem proper_path (u : Interaction) (Λ : ℝ) (z : Q) (t : ℝ) (f k : R) :
    proper u Λ (path z t) f k =
      ((Real.exp (-4/3*t) * (correction z f k + Real.exp (-t)^2 * degreeTwo z f k +
        Real.exp (-t)^4 * degreeFour z f k) +
        avg (f*k*region.read (fixed z (Real.exp (-t) • phi z)) (mass (Half.effective u Λ))) : ℝ) : ℂ) := by
  rw [proper_scale,geometric_fixed,coupling_exact]

#print axioms geometric_fixed
#print axioms geometric_zero
#print axioms proper_path
end ADM.Quantum.Retarded
