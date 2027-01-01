import SplitADMPairing
import SplitADMEnergy

/-!
At positive base data the ordinary polynomial derivative equals the ADM
energy jet with the additional derivative of the fifth power of the volume.
The momentum derivative is the lowered metric velocity for lapse f v⁵.
-/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Quantum

def state (x : Data) := vac (momentum x) (momentum_sym x)
def weighted (G : Metric chart) (f : R) := f * G.v ^ 5

def direction (G : Metric chart) (x : Data) (f : R) : Tensor R :=
  weighted G f • G.velocity (state x) (minimal 0)

theorem direction_sym (G : Metric chart) (x : Data) (f : R) : Sym (direction G x f) :=
  fun i j => congrArg (weighted G f * ·) (G.velocity_sym (state x) (minimal 0) i j)

private theorem both_zero (a : Tensor R) : both a 0 = 0 := by rw [both_act, zero_act, act_zero]

theorem normal_change (z : Q) (x : Data) (hx : metric x = (g z).q) (f : R)
    {T : Tensor R} (hT : Sym T) (Y : Tensor R) :
    avg (pair (slope (normal f) x false) (both (g z).q T) + pair (slope (normal f) x true) Y) =
    avg (f * rate (g z) (momentum x) (momentum_sym x) T (project Y)) := by
  have h := gen_derivative (normal f) x (both (g z).q T) Y
  simp only [gen, val_normal, metric_line, momentum_line, hx, project_eq (both_sym _ hT)] at h
  exact h.unique (density_derivative z _ (momentum_sym x) hT _ (project_sym Y) f)

theorem normal_p (z : Q) (x : Data) (hx : metric x = (g z).q) (f : R) :
    slope (normal f) x true = both (g z).q (direction (g z) x f) := by
  apply tensor_separates
  intro Y
  have h := normal_change z x hx f (T := 0) (fun _ _ => rfl) Y
  rw [both_zero, pair_zero, zero_add] at h
  rw [h, pair_comm _ Y, ← project_pair (both_sym _ (direction_sym (g z) x f)) Y]
  simp only [rate, Metric.energy_expansion, Metric.first_momentum, Metric.dv, pair_zero,
    mul_zero, zero_mul, add_zero, direction, both_mul, pair_mul, state, weighted]
  congr 1
  ring

/-- The extra term is symmetric in the two external smearings. -/
def volumeTerm (G : Metric chart) (x : Data) (f m : R) : R :=
  f * m * (5 * G.v^4 * G.v^5 * G.dv (G.velocity (state x) (minimal 0)) *
    G.energy (state x) (minimal 0))

theorem volumeTerm_sym (G : Metric chart) (x : Data) (f m : R) :
    volumeTerm G x f m = volumeTerm G x m f := by rw [volumeTerm, volumeTerm, mul_comm f m]

theorem along_normal (z : Q) (x : Data) (hx : metric x = (g z).q) (f m : R) :
    avg (pair (slope (normal f) x false) (slope (normal m) x true)) =
      avg (weighted (g z) f * (g z).along (state x) (minimal 0) (weighted (g z) m) +
        volumeTerm (g z) x f m) := by
  have h := normal_change z x hx f (direction_sym (g z) x m) 0
  rw [pair_zero, add_zero, project_zero] at h
  rw [normal_p z x hx m, h]
  have hs : (g z).speed (state x) (minimal 0) = 0 := by
    simp [Metric.speed, state, vac]
  unfold Metric.along
  rw [hs, mul_zero]
  congr 1
  simp only [rate, direction, volumeTerm, Metric.dv, pair_mul, state, weighted]
  ring

theorem normal_canonical (z : Q) (x : Data) (hx : metric x = (g z).q) (f m : R) :
    pb (normal f) (normal m) x =
      (g z).canonicalBracket (state x) (minimal 0) Torus.cell (weighted (g z) f) (weighted (g z) m) := by
  rw [pb_eq, pair_comm (slope (normal f) x true), map_sub,
    along_normal z x hx f m, along_normal z x hx m f, volumeTerm_sym _ _ f m,
    ← map_sub, add_sub_add_right_eq_sub]
  rfl

#print axioms direction_sym
#print axioms normal_change
#print axioms normal_p
#print axioms volumeTerm_sym
#print axioms along_normal
#print axioms normal_canonical

end ADM.SplitADM
