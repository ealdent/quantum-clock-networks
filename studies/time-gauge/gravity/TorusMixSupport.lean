import TorusMixData

/-! # Missing TT projections vanish on the nonlinear small chart

This holds in the presence of arbitrary homogeneous shear and momentum.
Spatial translations only alter the phase of the Fourier test.
-/
noncomputable section
namespace ADM.Quantum.TorusModuli.Mix
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open ScaleTT (waveRay₁ waveRay₂ waveRay₃ waveSites waveSum rayCosine)
open EinsteinVertex (wave₁ wave₂ wave₃ k₁ k₂ k₃ A₁ A₂ A₃)
open LatticeTT (TT tensor freq)
open LatticeShear (bending)
open LatticeCharge (idx)
open LatticeLift
open Response (flow Evolution window)

variable {S T : Finset Site} {s r c : ℝ} {n : ℕ}

open TensorForm (Ray forward_ne)
open LatticeChart (shifted)
open LocalHessian (phase sine sine_eval)

/-- A homogeneous term and a wave supported away from a ray both have
zero overlap with every phase and polarization of that ray. -/
theorem missing_field (k : Ray) (hk : ∀ j : Fin 2, (k,j) ∉ S)
    (A : Tensor ℝ) (a : ℝ) (x : Coord S) :
    avg (pair (tensor k.val A a) (field x)) = 0 := by
  have h₀ : avg (pair (tensor k.val A a) (uniform x.1)) = 0 := by
    rw [pair_comm]
    simp only [pair,uniform,tensor,smul_mul_assoc,one_mul,map_sum,map_smul,
      LatticeLift.mean_sine (forward_ne k.property),smul_zero,Finset.sum_const_zero]
  rw [field,pair_add,map_add,h₀,zero_add,← LatticeLift.field_pair,packT_tensor,
    LatticeChart.field,metric_pack,LatticeCharge.synth,map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hd : k.val ≠ i.1.val := by
    intro e
    exact hk i.2 ((Prod.ext (Subtype.ext e) rfl : (k,i.2) = i) ▸ hi)
  have hz (b : Fin 2) :
      Wheeler.pairing (LatticeTT.mode k.val A a) (TensorForm.vector (idx i b)) = 0 :=
    LatticeTT.pairing_other hd (TensorForm.no_reverse k i.1) _ _ _ _
  rw [LatticeCharge.sectionField,map_add,map_smul,map_smul,hz,hz,smul_zero,smul_zero,zero_add]

theorem missing_momentum (u : Chart S s c) (k : Ray) (hk : ∀ j : Fin 2, (k,j) ∉ S)
    {A : Tensor ℝ} (ha : TT k.val A) (a : ℝ) (d : Input S) :
    avg (pair (tensor k.val A a) (u.P d)) = 0 := by
  rw [Chart.P,pair_add,pair_rate,map_add,map_smul,missing_field k hk,
    (u.complement d).normal.orth (forward_ne k.property) ha,smul_zero,zero_add]

theorem shifted_test (z : Point) (p : LatticeTT.Lattice) (A : Tensor ℝ) (a : ℝ) :
    shifted z (tensor p A (a - phase p z)) = tensor p A a := by
  funext i j
  apply eval_ext
  intro x
  have hp : phase p (x+z) = phase p x + phase p z := by
    simp [phase,mul_add,Finset.sum_add_distrib]
  rw [shifted,eval_translate,tensor,tensor,map_smul,map_smul,sine_eval,sine_eval,hp,
    show phase p x + phase p z + (a - phase p z) = phase p x + a by ring]

theorem missing_translate (u : Chart S s c) (k : Ray) (hk : ∀ j : Fin 2, (k,j) ∉ S)
    {A : Tensor ℝ} (ha : TT k.val A) (a : ℝ) (d : Input S) (z : Point) :
    avg (pair (tensor k.val A a) (shifted z (u.P d))) = 0 := by
  rw [← shifted_test z,LatticeChart.avg_pair_shift,missing_momentum u k hk ha]

theorem detector_zero (hn : 0 < n) (h : Omits S n hn)
    (u : Chart S s c) (d : Input S) (z : Point) :
    avg (pair (detector n) (shifted z (u.P d))) = 0 := by
  rw [detector,wave₃,← ScaleTT.cosine_reflect]
  exact missing_translate u (waveRay₃ n hn) h (EinsteinVertex.tt₃ n).reverse _ d z

#print axioms missing_field
#print axioms missing_translate
#print axioms detector_zero
end ADM.Quantum.TorusModuli.Mix
