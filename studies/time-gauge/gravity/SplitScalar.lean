import SplitLift
import ADMVolume
import ADMKernel
import SplitTranslation

/-!
# A separated contraction of the scalar-square density

At a chosen metric, fix the lapse equal to its volume density. On
the entire scalar slice through that metric the contracted pair
reduces to a translated quadratic functional of the scalar alone.
The lapse stays fixed in every subsequent variation.
-/

noncomputable section
namespace ADM.Quantum.Resonance
open Wheeler TorusSpace
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

def inc (f : R) : Fields J := pack (0, f)

theorem inc_sym (f : R) : project region.flip (inc f) = inc f :=
  project_pack (0, f) (fun _ _ => rfl)

theorem pairing_inc (p : Fields J) (f : R) : pairing p (inc f) = avg (p none * f) := by
  simp only [inc, pairing_def, Fintype.sum_option, pack,
    Pi.zero_apply, mul_zero, map_zero, Finset.sum_const_zero, add_zero]

def slice (z : Q) (f : R) := config (g z).q f (admissible z)

theorem slice_self (z : Q) : slice z (phi z) = z := Subtype.ext (data_eq z)

theorem slice_move (z : Q) (f h : R) (t : ℝ) :
    region.move (slice z f) (inc h) t = slice z (f + t • h) := by
  have e : (slice z f).val + t • project region.flip (inc h) = (slice z (f + t • h)).val := by
    rw [inc_sym]
    funext i
    rcases i with _ | ⟨i,j⟩
    · rfl
    · change (g z).q i j + t • (0 : R) = (g z).q i j
      rw [smul_zero, add_zero]
  have hc : (slice z f).val + t • project region.flip (inc h) ∈ region.carrier :=
    e.symm ▸ (slice z (f + t • h)).property
  apply Subtype.ext
  rw [Region.move, dif_pos hc]
  exact e

def square : L := scalar * scalar

theorem mom_square (z : Q) : region.mom z square = inc (2 * phi z) := by
  apply mom_of_symmetric z square (0, 2 * phi z) (fun _ _ => rfl)
  intro u hu
  rw [square, Region.velocity_mul, velocity_scalar, project_pack _ hu, unpack_pack,
    read_scalar, Symbol.test]
  change avg _ = avg (pair (0 : Tensor R) u.1 + 2 * phi z * u.2)
  rw [zero_pair, zero_add]
  congr 1
  ring

theorem kernel_square (z : Q) :
    (kernel (g z).v).A z (region.mom z square) = inc (phi z) := by
  rw [kernel_A, mom_square, inc, inc, unpack_pack, Symbol.A_eq]
  apply congrArg pack
  apply Prod.ext
  · have h : Symbol.K (g z) (0 : Tensor R) = 0 := by
      funext i j
      simp [Symbol.K, both, pair_zero]
    simp only [h, smul_zero]
  · change (g z).v * half R * (g z).w * (2 * phi z) = phi z
    calc
      _ = ((g z).v * (g z).w) * (2 * half R) * phi z := by ring
      _ = _ := by rw [(g z).volume, two_half, one_mul, one_mul]

def probe (e : Point) (N : R) (z : Q) :=
  splitPair e (region.mom z square) ((kernel N).A z (region.mom z square))

def correlation (e : Point) (f : R) := avg ((2 * f) * translate e f)

theorem probe_value (e : Point) (z : Q) :
    probe e (g z).v z = correlation e (phi z) := by
  rw [probe, kernel_square, mom_square]
  simp only [correlation, splitPair, inc, Fintype.sum_option,
    pack, Pi.zero_apply, zero_mul, map_zero, Finset.sum_const_zero, add_zero]

theorem probe_slice (e : Point) (z : Q) (f : R) :
    probe e (g z).v (slice z f) = correlation e f :=
  probe_value e (slice z f)

#print axioms slice_move
#print axioms mom_square
#print axioms kernel_square
#print axioms probe_value
#print axioms probe_slice
end ADM.Quantum.Resonance
