import AntisymCalibration
import AntisymExpansion

/-! # Exact finite-scale extraction with matter probes only -/
noncomputable section
namespace ADM.Quantum.Response.Antisym
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

/-- All four terms are words in the normals and linear scalar probes.
There is no metric-dependent smearing in their specification. -/
def measured (H : R → Op) (r s f n a : R) : Op :=
  (3:ℂ) • cross H r s f n a - (7:ℂ) • cross H r s 1 n (a*f) +
    (2:ℂ) • (cross H (r*f) s 1 n a + cross H r (s*f) 1 n a)

def calibrated (H : R → Op) (r s f n a : R) : Op :=
  (Complex.I / 5) • measured H r s f n a

private def transfer (t : ℝ) : L × L →+ Op where
  toFun p := ex (-4/3*t) • (out p.1 + ex (-2*t) • out p.2)
  map_zero' := by simp only [Prod.fst_zero,Prod.snd_zero,out,mult_zero,smul_zero,zero_add]
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,out,mult_add,smul_add]
    abel

private theorem combo (t : ℝ) (p q r s : L × L) :
    (3:ℂ) • transfer t p - (7:ℂ) • transfer t q + (2:ℂ) • (transfer t r + transfer t s) =
      transfer t ((3:ℕ) • p - (7:ℕ) • q + (2:ℕ) • (r+s)) := by
  have sub (x y : L × L) : transfer t (x-y) = transfer t x - transfer t y := map_sub (transfer t) x y
  rw [map_add,sub,map_nsmul,map_nsmul,map_nsmul,map_add,
    ← Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_smul_eq_nsmul ℂ]
  norm_num

private def dataPair (r s f a : R) : L × L := (leading r s f a, correction r s f a)

private theorem coefficients (r s f a : R) :
    (3:ℕ) • dataPair r s f a - (7:ℕ) • dataPair r s 1 (a*f) +
      (2:ℕ) • (dataPair (r*f) s 1 a + dataPair r (s*f) 1 a) = (5 * metricProbe r s f a,0) := by
  apply Prod.ext
  · change (3:ℕ) • leading r s f a - (7:ℕ) • leading r s 1 (a*f) +
        (2:ℕ) • (leading (r*f) s 1 a + leading r (s*f) 1 a) = 5 * metricProbe r s f a
    simp only [nsmul_eq_mul,Nat.cast_ofNat,calibrated_leading]
  · change (3:ℕ) • correction r s f a - (7:ℕ) • correction r s 1 (a*f) +
        (2:ℕ) • (correction (r*f) s 1 a + correction r (s*f) 1 a) = 0
    simp only [nsmul_eq_mul,Nat.cast_ofNat,calibrated_correction]

theorem measured_eq (t : ℝ) (u : Interaction) (Λ : ℝ) (r s f n a : R) :
    measured (scaled t u Λ) r s f n a =
      (-5*Complex.I*ex (-4/3*t)) • mult (metricProbe r s f (n*a)) := by
  have e (r s f a : R) : cross (scaled t u Λ) r s f n a = transfer t (dataPair r s f (n*a)) :=
    cross_eq _ _ _ _ _ _ _ _
  rw [measured,e,e,e,e,← mul_assoc n a f]
  rw [combo,coefficients]
  have h : (5 * metricProbe r s f (n*a), (0:L)) = (5:ℕ) • (metricProbe r s f (n*a),(0:L)) := by
    apply Prod.ext
    · exact (show 5 * metricProbe r s f (n*a) = (5:ℕ) • metricProbe r s f (n*a) by
        rw [nsmul_eq_mul,Nat.cast_ofNat])
    exact (smul_zero (5:ℕ)).symm
  rw [h,map_nsmul,← Nat.cast_smul_eq_nsmul ℂ,Nat.cast_ofNat]
  change (5:ℂ) • (ex (-4/3*t) • (out _ + ex (-2*t) • out 0)) = _
  rw [out,out,mult_zero,smul_zero,smul_zero,add_zero,smul_smul,smul_smul]
  congr 1
  ring

/-- An exact identity at every finite dilation, lapse and interaction. -/
theorem calibrated_eq (t : ℝ) (u : Interaction) (Λ : ℝ) (r s f n a : R) :
    calibrated (scaled t u Λ) r s f n a =
      ex (-4/3*t) • mult (metricProbe r s f (n*a)) := by
  rw [calibrated,measured_eq,smul_smul]
  congr 1
  linear_combination -ex (-4/3*t) * Complex.I_mul_I

#print axioms measured_eq
#print axioms calibrated_eq
end ADM.Quantum.Response.Antisym
