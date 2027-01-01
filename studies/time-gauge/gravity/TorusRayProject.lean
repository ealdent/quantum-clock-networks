import TorusRayEmbed

/-! # Coherent weight after projection onto the global translation constraint -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Ray
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
variable {S : Finset Site}

def onto (x : Space) : neutral := neutral.orthogonalProjection x

def prepared (x : Space) : neutral := (‖onto x‖ : ℂ)⁻¹ • onto x

theorem entry_le (x : Fock (Mode S)) (μ : Occ S) (hμ : TorusQuantum.momentum μ = 0) :
    ‖x μ‖ ≤ ‖onto (insert S x)‖ := by
  have hm : momentum (μ.map (embed S)) = 0 := by rw [momentum_embed,hμ]
  have he : ⟪ket _ hm,onto (insert S x)⟫_ℂ = x μ := by
    rw [onto,Submodule.inner_orthogonalProjection_eq_of_mem_left]
    exact insert_entry x μ
  have hh := norm_inner_le_norm (𝕜:=ℂ) (ket _ hm) (onto (insert S x))
  rwa [he,ket_unit,one_mul] at hh

theorem onto_ne (x : Space) {K : ℝ} (h : 1 ≤ K * ‖onto x‖^2) : ‖onto x‖ ≠ 0 := by
  intro he
  norm_num [he] at h

theorem prepared_unit (x : Space) {K : ℝ} (h : 1 ≤ K * ‖onto x‖^2) : ‖prepared x‖ = 1 := by
  rw [prepared,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (norm_nonneg _),inv_mul_cancel₀ (onto_ne x h)]

theorem prepared_scale (x : Space) {K : ℝ} (h : 1 ≤ K * ‖onto x‖^2) :
    (‖onto x‖ : ℂ) • (prepared x).val = (onto x).val := by
  have he : (‖onto x‖ : ℂ) ≠ 0 := by exact_mod_cast onto_ne x h
  change (‖onto x‖ : ℂ) • ((‖onto x‖ : ℂ)⁻¹ • (onto x).val) = _
  exact smul_inv_smul₀ he _

variable (f : (AllMode → ℂ) → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)
  (hi : ∀ j : I, Invariant (component j) f) (hp : ∀ z, 0 ≤ f z)
include hi hp

theorem onto_le (x : Space) :
    (⟪(onto x).val,operator f hf hC (onto x).val⟫_ℂ).re ≤ (⟪x,operator f hf hC x⟫_ℂ).re := by
  let p := (onto x).val
  let A := operator f hf hC
  have eq : ⟪x-p,A p⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero (K:=neutral) x _ (operator_preserves f hf hC hi (onto x).property)
  have eq' : ⟪p,A (x-p)⟫_ℂ = 0 := by
    have e : ⟪A p,x-p⟫_ℂ = ⟪p,A (x-p)⟫_ℂ := (operator_selfAdjoint f hf hC).isSymmetric _ _
    rw [← e,← inner_conj_symm,eq,map_zero]
  have hz : 0 ≤ (⟪x-p,A (x-p)⟫_ℂ).re := operator_positive f hf hC hp _
  rw [inner_sub_left,eq',sub_zero,map_sub,inner_sub_right,Complex.sub_re] at hz
  rw [inner_sub_left,sub_eq_zero] at eq
  rw [eq] at hz
  exact sub_nonneg.mp hz

theorem prepared_le (x : Space) {K : ℝ} (hK : 0 ≤ K) (h : 1 ≤ K * ‖onto x‖^2) :
    (⟪(prepared x).val,operator f hf hC (prepared x).val⟫_ℂ).re ≤
      K * (⟪x,operator f hf hC x⟫_ℂ).re := by
  refine le_trans (le_mul_of_one_le_left (operator_positive f hf hC hp (prepared x).val) h) ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK
  refine le_trans ?_ (onto_le f hf hC hi hp x)
  rw [← prepared_scale x h,map_smul,inner_smul_right,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,pow_two,mul_assoc]

#print axioms entry_le
#print axioms prepared_le
end ADM.Quantum.AntiWick.Infinite.Ray
