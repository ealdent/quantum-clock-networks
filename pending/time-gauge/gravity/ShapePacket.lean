import ShapeReading
import HalfFock

/-! A normalized one-field probe in the actual half-density Hilbert space. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open HalfFock
open scoped InnerProductSpace

def mode (z : Q) : R := (Real.sqrt (normSq z))⁻¹ • reference z

theorem mode_shape {y z : Q} {f : R} (hf : Positive f) (h : (g y).q = f • (g z).q) :
    mode y = mode z := by rw [mode,mode,normSq,normSq,reference_shape hf h]

theorem mode_run (r : ℝ) (z : Q) (T : R) : mode (run r z T) = mode z := by
  rw [mode,mode,normSq,normSq,run_reference]

theorem mode_pos {z : Q} (hz : Regular z) : Positive (mode z) := by
  intro x
  rw [mode,map_smul,smul_eq_mul]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (normSq_pos hz))) (reference_pos hz x)

theorem shift_mode {z : Q} (hz : Regular z) (X : Vec R) (x : Point) :
    HasDerivAt (fun t => eval x (mode (region.move z ((tangent X).X z) t)))
      (eval x (Half.rate (1/2) X (mode z))) 0 := by
  have h := (shift_normSq hz X).sqrt (by rw [Region.start]; exact (normSq_pos hz).ne')
  have hi := h.inv (by rw [Region.start]; exact (Real.sqrt_pos.mpr (normSq_pos hz)).ne')
  have hd := hi.mul ((shift_reference hz X).pointwise x)
  simp only [Pi.inv_apply,Region.start,zero_div,neg_zero,zero_mul,zero_add] at hd
  simp only [mode,map_smul,smul_eq_mul]
  rw [Half.rate,dir_real,mul_smul_comm,smul_comm (1/2 : ℝ),← smul_add,map_smul,smul_eq_mul]
  exact hd

def probe (z : Q) : Space := embed (field (mode z))
def modulated (z : Q) (T : R) : Space := embed (field (mode z * T))

theorem probe_overlap {z : Q} (hz : Regular z) (T : R) :
    ⟪probe z,modulated z T⟫_ℂ = (weighted z T : ℂ) := by
  rw [probe,modulated,embed_field,mode,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,weighted]
  congr 1
  rw [← mul_assoc,← mul_inv,← sq,Real.sq_sqrt (normSq_pos hz).le,div_eq_inv_mul]

theorem probe_normalized {z : Q} (hz : Regular z) : ‖probe z‖ = 1 := by
  have h := InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) (probe z)
  have e := probe_overlap hz ((1:ℝ) • (1:R))
  rw [weighted_const hz] at e
  have h1 : modulated z ((1:ℝ) • (1:R)) = probe z := by rw [modulated,one_smul,mul_one]; rfl
  rw [h1] at e
  rw [e] at h
  change ‖probe z‖ ^ 2 = 1 at h
  nlinarith [norm_nonneg (probe z)]

theorem reading_overlap (r : ℝ) {z : Q} (hz : Regular z) :
    ⟪probe z,modulated z (clock r z)⟫_ℂ = (reading r z : ℂ) :=
  probe_overlap hz _

theorem modulation_injective {z : Q} (hz : Regular z) :
    Function.Injective (modulated z) := by
  intro a b hab
  have h := embed_injective hab
  change HalfFock.field (mode z * a) = HalfFock.field (mode z * b) at h
  have e := congrArg (fun p : HalfFock.P => p.val (mode z * a - mode z * b)) h
  simp only [field_val,B,Complex.ofReal_inj] at e
  have hv : mode z * a = mode z * b :=
    sub_eq_zero.mp (avg_square _ (by rw [sub_mul,map_sub,e,sub_self]))
  apply eval_ext
  intro x
  have hx := congrArg (eval x) hv
  rw [map_mul,map_mul] at hx
  exact mul_left_cancel₀ (mode_pos hz x).ne' hx

theorem packet_constant_iff {z : Q} (hz : Regular z) (T : R) (t : ℝ) :
    modulated z T = (t:ℂ) • probe z ↔ T = t • (1:R) := by
  have h : modulated z (t • (1:R)) = (t:ℂ) • probe z := by
    rw [modulated,mul_smul_comm,mul_one,field_smul,map_smul,probe]
  rw [← h,(modulation_injective hz).eq_iff]

#print axioms shift_mode
#print axioms probe_normalized
#print axioms reading_overlap
#print axioms modulation_injective
#print axioms packet_constant_iff

end ADM.Quantum.ShapeTime
