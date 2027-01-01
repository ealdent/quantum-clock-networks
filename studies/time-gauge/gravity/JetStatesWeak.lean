import HJWeakModes

/-!
# Localized high-frequency scalar probes

The principal energy term follows from the weak eigenmode relation.
One more spatial integration by parts leaves a fixed correction times
the squared sine. The amplitude of the correction decays as k⁻².
-/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace HJ Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 215000
set_option maxHeartbeats 950000

def gradPair (a b : R) := dot (grad chart a) (grad chart b)
def gradientEnergy (a : R) := (1/2:ℝ) • gradPair a a
def carrier (h : R) (k : ℕ) := (2/(k:ℝ)) • (h*mode k)

private theorem symm (a b : R) : gradPair a b = gradPair b a := dot_comm _ _

private theorem mul_right (a b c : R) : gradPair a (b*c) =
    b * gradPair a c + c * gradPair a b := by
  rw [gradPair,grad_mul,dot_add,dot_mul,dot_mul]
  rfl

private theorem mul_left (a b c : R) : gradPair (a*b) c =
    a * gradPair b c + b * gradPair a c := by
  rw [symm,mul_right,symm c b,symm c a]

private theorem scale (c : ℝ) (a : R) :
    gradPair (c • a) (c • a) = (c^2) • gradPair a a := by
  simp only [gradPair,dot,grad,Derivation.map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,
    pow_two,Finset.smul_sum]

def correction (N h : R) :=
  2*(N * gradPair h h) + chart.div ((h*h) • grad chart N)

theorem exact_identity (N h m : R) :
    2*(N * gradPair (h*m) (h*m)) +
      chart.div ((m*m) • ((h*h) • grad chart N)) =
    2*gradPair ((N*(h*h))*m) m + correction N h * (m*m) := by
  have e : chart.dir ((h*h) • grad chart N) (m*m) = (h*h) * gradPair N (m*m) := by
    change dot ((h*h) • grad chart N) (grad chart (m*m)) = _
    rw [dot_comm,dot_mul,dot_comm]
    rfl
  rw [Electric.Chart.div_mul,e,correction]
  simp only [mul_left,mul_right,symm m h]
  ring

theorem integrated_identity (N h : R) (k : ℕ) :
    avg (N * gradPair (h*mode k) (h*mode k)) =
      (k : ℝ)^2 * avg ((N*(h*h))*(mode k*mode k)) +
        1/2 * avg (correction N h * (mode k*mode k)) := by
  have e := congrArg avg (exact_identity N h (mode k))
  have d : avg (chart.div ((mode k * mode k) • ((h*h) • grad chart N))) = 0 :=
    total_derivative integral _
  have f : avg (gradPair (N*(h*h)*mode k) (mode k)) =
      (k:ℝ)^2 * avg ((N*(h*h))*(mode k*mode k)) := by
    rw [gradPair,mode_energy,show mode k*(N*(h*h)*mode k) = N*(h*h)*(mode k*mode k) by ring]
  rw [map_add,d,add_zero,two_mul,map_add,map_add,two_mul,map_add,f] at e
  linarith

theorem tested (N h : R) {k : ℕ} (hk : 0 < k) :
    avg (N * gradientEnergy (carrier h k)) =
      2*avg ((N*(h*h))*(mode k*mode k)) +
        avg (correction N h * (mode k*mode k)) / (k:ℝ)^2 := by
  rw [gradientEnergy,carrier,scale,smul_smul,mul_smul_comm,map_smul,smul_eq_mul,integrated_identity]
  have hn : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp

theorem weak_energy (N h : R) :
    Tendsto (fun k => avg (N * gradientEnergy (carrier h k))) atTop (𝓝 (avg (N*(h*h)))) := by
  have hp : Tendsto (fun k : ℕ => (k:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have e := ((Oscillation.weak_square (N*(h*h))).const_mul (2:ℝ)).add
    ((Oscillation.weak_square (correction N h)).div_atTop hp)
  have t : (2:ℝ) * (1/2 * avg (N*(h*h))) + 0 = avg (N*(h*h)) := by ring
  rw [t] at e
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (tested N h hk).symm

#print axioms exact_identity
#print axioms integrated_identity
#print axioms weak_energy
end ADM.Quantum.JetStates
