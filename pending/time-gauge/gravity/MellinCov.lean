import ShapeSectorScale
import MomentRead

/-! # Covariance of the Mellin reading under finite scale transport

For offset k, pulling the invariant ratio along the path produces the
character with exponent −4(α−k). The family sweep has a compensating
4k in its degree. The remaining character is independent of the term. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Wheeler HJ Retarded
open Order Order.Family
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

variable {z : Q} {p : ℕ → Wave}

theorem exponent_path (α : ℂ) (hz : ShapeTime.Regular z) (t : ℝ) :
    exponent α (region.read (path z t) invariantRatio) (ratio_pos (path_regular hz t)) =
      Complex.exp (-4*α*(t:ℂ)) • exponent α (region.read z invariantRatio) (ratio_pos hz) := by
  apply ContinuousMap.ext
  intro x
  rw [ContinuousMap.smul_apply,smul_eq_mul,exponent_apply,exponent_apply,
    ratio_path,map_smul,smul_eq_mul,Real.log_mul (Real.exp_pos _).ne' (ratio_pos hz x).ne',
    Real.log_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem sweep_amp (α : ℂ) (start : ℤ) (t : ℝ) (k : ℕ) :
    amp (-(baseDegree start 12 k)) t =
      Complex.exp (((start:ℂ)/3 + 4*α)*(t:ℂ)) * Complex.exp (-4*(α-(k:ℂ))*(t:ℂ)) := by
  rw [amp,character,ex,baseDegree,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- An arbitrary tower element transforms by a single character even
if it involves several offsets, scalar weights or polynomial coefficients. -/
theorem readPower_sweep_general (α : ℂ) (start : ℤ) (hz : ShapeTime.Regular z) (t : ℝ)
    (hp : p ∈ tower invariantRatio) :
    readPower α z (sweep (baseDegree start 12) t p) =
      Complex.exp (((start:ℂ)/3 + 4*α)*(t:ℂ)) * readPower α (path z t) p := by
  have ht := path_regular hz t
  suffices h : p ∈ tower invariantRatio ∧
      readPower α z (sweep (baseDegree start 12) t p) =
        Complex.exp (((start:ℂ)/3 + 4*α)*(t:ℂ)) * readPower α (path z t) p from h.2
  refine tower_induction hp (P := fun u => u ∈ tower invariantRatio ∧
      readPower α z (sweep (baseDegree start 12) t u) =
        Complex.exp (((start:ℂ)/3 + 4*α)*(t:ℂ)) * readPower α (path z t) u) ?_ ?_ ?_ ?_
  · intro k f A w hf
    refine ⟨tower_term _ k f A w hf,?_⟩
    rw [shape_sweep_term start t k f A w hf,readPower_smul α hz _
      (tower_term _ k f (pull t A) (pre t w) hf),readPower_term α hz _ _ _ _ hf,
      readPower_term α ht _ _ _ _ hf,pull_read,pre_at,exponent_path _ hz t,
      mul_smul_comm,map_smul,smul_eq_mul,sweep_amp α start t k]
    ring
  · refine ⟨(tower _).zero_mem,?_⟩
    rw [map_zero,readPower_zero,readPower_zero,mul_zero]
  · rintro u v ⟨hu,eu⟩ ⟨hv,ev⟩
    refine ⟨(tower _).add_mem hu hv,?_⟩
    rw [map_add,readPower_add α hz (shape_sweep start t u hu) (shape_sweep start t v hv),
      readPower_add α ht hu hv,eu,ev,mul_add]
  · rintro c u ⟨hu,eu⟩
    refine ⟨(tower _).smul_mem c hu,?_⟩
    rw [map_smul,readPower_smul α hz c (shape_sweep start t u hu),
      readPower_smul α ht c hu,eu,mul_left_comm]

/-- The detector exponent cancels the real weight of the sweep.
No spectral block assumption is needed. -/
theorem readPower_sweep (m : ℝ) {r : ℝ} (hr : r ≠ 0) (hz : ShapeTime.Regular z) (t : ℝ)
    (hp : p ∈ tower invariantRatio) :
    readPower (alpha m r) z (sweep (baseDegree (-3) 12) t p) =
      Complex.exp (Complex.I * (m:ℂ) * (t:ℂ) / (r:ℂ)) * readPower (alpha m r) (path z t) p := by
  rw [readPower_sweep_general _ _ hz _ hp]
  have hrc := Complex.ofReal_ne_zero.mpr hr
  have e : (((-3:ℤ):ℂ)/3+4*alpha m r)*(t:ℂ) = Complex.I * (m:ℂ) * (t:ℂ) / (r:ℂ) := by
    unfold alpha
    push_cast
    field_simp
    ring
  rw [e]

/-- The independent scalar dilation commutes with specialization,
since it leaves the invariant ratio fixed. -/
theorem readPower_spin (α : ℂ) (hz : ShapeTime.Regular z) (s : ℝ)
    (hp : p ∈ tower invariantRatio) :
    readPower α z (spin s p) = readPower α (rescalar s z) p := by
  have hs : ShapeTime.Regular (rescalar s z) := fixed_regular hz _
  exact tendsto_nhds_unique (readPower_limit α hz (shape_spin s p hp))
    (readPower_limit α hs hp)

#print axioms readPower_spin
#print axioms exponent_path
#print axioms readPower_sweep_general
#print axioms readPower_sweep
end ADM.Quantum.Response.Mellin
