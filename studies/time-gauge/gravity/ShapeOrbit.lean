import ShapeMean
import ShapeExp
import ShapePacket
import ShapeObstruction

/-! The signed coordinate and rate are realized by exact integral curves
of the ADM volume-phase drift. The normal profile is arbitrary. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


theorem run_zero (r : ℝ) (z : Q) : run r z 0 = z := by
  have h : expField (0:R) = 1 := by
    apply eval_ext
    intro y
    rw [exp_eval,map_zero,Real.exp_zero,map_one]
  apply Subtype.ext
  change pack (expField ((4*r/3) • (0:R)) • (g z).q,phi z) = z.val
  rw [smul_zero,h,one_smul]
  exact pack_unpack _

theorem run_add (r : ℝ) (z : Q) (T S : R) :
    run r (run r z T) S = run r z (T + S) := by
  have h : expField ((4*r/3) • S) * expField ((4*r/3) • T) =
      expField ((4*r/3) • (T+S)) := by
    apply eval_ext
    intro x
    rw [map_mul,exp_eval,exp_eval,exp_eval,smul_add,map_add,Real.exp_add,mul_comm]
  apply Subtype.ext
  change pack (expField ((4*r/3) • S) • (expField ((4*r/3) • T) • (g z).q),phi z) =
    pack (expField ((4*r/3) • (T+S)) • (g z).q,phi z)
  rw [smul_smul,h]

private theorem zero_vector_field (z : Q) : (tangent 0).X z = 0 := by
  rw [tangent_X]
  funext j
  rcases j with _ | ⟨i,j⟩ <;> simp [pack,Symbol.v,lie,Electric.Chart.dir]

def orbit (c : ℝ) (z : Q) (N : R) (s : ℝ) := run (rate c) z (s • N)

theorem orbit_generated (c : ℝ) (z : Q) (N : R) (t : ℝ) :
    MovingAt (orbit c z N) c N 0 t := by
  intro j
  rw [zero_vector_field,zero_add,drift_eq,scale_project]
  let f := (-c/2:ℝ) • N
  have e (s : ℝ) : (4 * rate c / 3) • (s • N) = s • f := by
    rw [show 4 * rate c / 3 = -c/2 by unfold rate; ring,smul_comm]
  rcases j with _ | ⟨i,j⟩
  · exact JetVariation.const (phi z)
  change JetVariation (fun s => expField ((4*rate c/3) • ((t+s) • N)) * (g z).q i j)
    (f * (expField ((4*rate c/3) • (t • N)) * (g z).q i j))
  simp only [e]
  simp only [_root_.add_smul]
  have v := jet_exp_mul (JetVariation.line (t • f) f) (JetVariation.const ((g z).q i j))
  rw [zero_smul,add_zero,add_zero] at v
  rw [mul_comm f _,mul_assoc]
  exact v

theorem orbit_reading {c : ℝ} (hc : c ≠ 0) {z : Q} (hz : Regular z) (N : R) (t : ℝ) :
    clock (rate c) (orbit c z N t) = clock (rate c) z + t • N ∧
    reading (rate c) (orbit c z N t) = reading (rate c) z + t * weighted z N := by
  have hr : rate c ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hc) (by norm_num)
  refine ⟨run_clock hr hz _,?_⟩
  rw [orbit,reading_run hr hz,weighted,weighted,mul_smul_comm,mul_smul_comm,
    map_smul,smul_eq_mul,mul_div_assoc]

theorem realize_history {c : ℝ} (hc : c ≠ 0) (φ T N : R) :
    ∃ Z : ℝ → Q, ∀ t : ℝ, MovingAt Z c N 0 t ∧ phi (Z t) = φ ∧ Regular (Z t) ∧
      clock (rate c) (Z t) = T + t • N ∧ mode (Z t) = mode (Z 0) := by
  have hr : rate c ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hc) (by norm_num)
  obtain ⟨z,hφ,hz,ht⟩ := clock_onto hr φ T
  refine ⟨orbit c z N,fun t => ⟨orbit_generated c z N t,hφ,run_regular _ hz _,?_,?_⟩⟩
  · rw [(orbit_reading hc hz N t).1,ht]
  · rw [orbit,orbit,mode_run,mode_run]

#print axioms run_add
#print axioms orbit_generated
#print axioms orbit_reading
#print axioms realize_history
end ADM.Quantum.ShapeTime
