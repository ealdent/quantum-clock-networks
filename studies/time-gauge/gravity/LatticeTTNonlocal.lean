import LatticeTTNorm
import LatticeTTPolarizations
import LocalHessianPolynomial

/-! The cubic parity-even TT form cannot even agree in diagonal matrix
elements with a finite differential operator along one ray. -/
noncomputable section
namespace ADM.Quantum.LatticeTT
open TorusSpace Wheeler
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value
open LocalHessian (profile C S_eval C_eval response Differential)
variable {p : Lattice} {A : Tensor ℝ}

theorem freq_dilate (p : Lattice) (k : ℕ) : freq (k • p) = (k:ℝ) * freq p := by
  have e : freqSq (k • p) = (k:ℝ)^2 * freqSq p := by
    simp only [freqSq,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,
      mul_pow,Finset.mul_sum]
  rw [freq,freq,e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]

theorem dilate_ne (hp : p ≠ 0) {k : ℕ} (hk : 0 < k) : k • p ≠ 0 := by
  have e : 0 < freq (k • p) := by rw [freq_dilate]; exact mul_pos (by positivity) (freq_pos hp)
  intro h
  rw [h] at e
  simp [freq,freqSq] at e

theorem TT.dilate (h : TT p A) (k : ℕ) : TT (k • p) A := by
  refine ⟨h.1,h.2.1,fun j => ?_⟩
  simp only [Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,
    mul_assoc,← Finset.mul_sum,h.2.2,mul_zero]

theorem profile_mode (p : Lattice) (A : Tensor ℝ) (r : ℝ) :
    profile (pack (A,0)) (sine p r) = mode p A r := by
  funext j
  rcases j with _ | ⟨i,j⟩
  · exact zero_smul ℝ (sine p r)
  · rfl

theorem phase_dilate (p : Lattice) (k : ℕ) (x : Point) :
    phase (k • p) x = (k:ℝ) * phase p x := by
  simp only [phase,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,
    mul_assoc,Finset.mul_sum]

theorem sine_dilate (p : Lattice) (r : ℝ) (k : ℕ) :
    LocalHessian.S p r k = sine (k • p) r := by
  apply eval_ext
  intro x
  rw [S_eval,sine_eval,phase_dilate]

theorem cosine_dilate (p : Lattice) (r : ℝ) (k : ℕ) :
    C p r k = sine (k • p) (r + Real.pi/2) := by
  rw [phase_quarter]
  apply eval_ext
  intro x
  rw [C_eval,cosine_eval,phase_dilate]

theorem cubic_ray (p : Lattice) (A : Tensor ℝ) (r : ℝ)
    {B : Module.End ℝ (Fields J)} (hb : ∀ j, Differential (fun v => B v j))
    {c : ℝ} (h : ∀ k : ℕ, 0 < k →
      response B (mode (k • p) A r) + response B (mode (k • p) A (r + Real.pi/2))
        = (k:ℝ)^3 * c) : c = 0 := by
  obtain ⟨P,hP⟩ := LocalHessian.trace_polynomial hb (pack (A,0)) p r
  apply LocalHessian.cubic_zero P
  intro k hk
  rw [← hP,sine_dilate,cosine_dilate,profile_mode,profile_mode,h k hk]

/-- Even arbitrary fixed smooth spatial coefficients are allowed.
Only diagonal elements on unit real TT standing waves are tested. -/
theorem no_local_cubic {B : Module.End ℝ (Fields J)}
    (hb : ∀ j, Differential (fun v => B v j))
    (hc : ∀ (p : Lattice) (A : Tensor ℝ) (r : ℝ), p ≠ 0 → TT p A → pair A A = 2 →
      pairing (B (mode p A r)) (mode p A r) = (freq p)^3) : False := by
  let q : Lattice := fun _ => 1
  have hq : q ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  obtain ⟨X,hx,hu⟩ := exists_normalized hq
  have e : 2 * (freq q)^3 = 0 := by
    apply cubic_ray q X 0 hb
    intro k hk
    rw [response,response,hc _ _ _ (dilate_ne hq hk) (hx.dilate k) hu,
      hc _ _ _ (dilate_ne hq hk) (hx.dilate k) hu,freq_dilate]
    ring
  exact (mul_pos (by norm_num) (pow_pos (freq_pos hq) 3)).ne' e

#print axioms TT.dilate
#print axioms cubic_ray
#print axioms no_local_cubic
end ADM.Quantum.LatticeTT
