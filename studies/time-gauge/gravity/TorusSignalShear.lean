import TorusSignalWeighted

/-! # A direction-independent normalization of the five shear probes -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open TorusSpace Wheeler
open LatticeTT (Lattice freqSq freqSq_pos)
open LatticeLift LatticeReduced
open LatticeShear (shear_probe longitudinal shear_entry)
open LatticeCharge (Site)
open TorusModuli (uniform_project uniform_pair)

private theorem norm_long (k : Lattice) :
    avg (pair (longitudinal k) (longitudinal k)) = (freqSq k)^2 := by
  simp only [longitudinal,pair,smul_mul_assoc,one_mul,map_sum,map_smul,avg_one,
    smul_eq_mul,mul_one,freqSq]
  rw [sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem norm_shear {k : Lattice} (hk : k ≠ 0) :
    avg (pair (LatticeShear.shear k) (LatticeShear.shear k)) = 6 := by
  have hd : pair delta (longitudinal k) = freqSq k • (1:R) := by
    rw [pair_delta,diag,LatticeTT.freqSq]
    simp only [longitudinal,sq,Finset.sum_smul]
  rw [shear_entry,(shear_probe hk).trace,pair_comm (longitudinal k),shear_entry,hd,
    map_sub,map_zero,map_smul,map_sub,map_smul,map_smul,norm_long,avg_one]
  simp only [smul_eq_mul]
  have h := (freqSq_pos hk).ne'
  field_simp
  ring

theorem weights_sq (j : Site) : ∑ i, (weights j i)^2 = 6 := by
  have hk := TensorForm.forward_ne j.1.property
  simp only [sq,weights]
  rw [← uniform_pair,uniform_project (shear_probe hk),norm_shear hk]

theorem weights_l1 (j : Site) : ∑ i, |weights j i| < 6 := by
  have h : ∑ i, |weights j i| ≤ ∑ i, ((weights j i)^2+1)/2 :=
    Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (|weights j i| - 1),sq_abs (weights j i)]
  rw [← Finset.sum_div,Finset.sum_add_distrib,weights_sq] at h
  norm_num at h
  linarith

theorem large (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : Site) {s c : ℝ}
    (u : TorusAtlas.Atlas s c) : ∃ g, amplitude b ρ s j / 6 < |coefficient b ρ j u g| := by
  have hA := amplitude_pos b ρ s j
  by_contra! h
  have he : amplitude b ρ s j ≤ (∑ g, |weights j g|) * (amplitude b ρ s j / 6) := by
    rw [← coefficients b ρ j u,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [coefficients]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))
  nlinarith [mul_lt_mul_of_pos_right (weights_l1 j) hA]

#print axioms weights_sq
#print axioms large
end ADM.Quantum.AntiWick.Infinite.Signal
