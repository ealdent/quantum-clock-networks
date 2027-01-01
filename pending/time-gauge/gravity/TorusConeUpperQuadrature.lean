import TorusConeUpperVertex

/-! # Quadrature estimates for the exact physical matrix -/
noncomputable section
namespace ADM.Quantum.TorusCone.Upper
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open LatticeTT (freq TT tensor pol projectTT)
open TensorForm (Ray Forward forward_ne)
open ScaleTT (waveTrace waveMomentum)
open LatticeReduced (kineticCubic curvatureCubic dual stiffness)
open EinsteinVertex (vertex angular k₁ k₂ k₃ A₁ A₂ A₃ tt₁ tt₂ tt₃)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open TorusQuantum (Occ wave wave_card pure_wave global_sector model momentum momentum_zero Width)
open TorusForm (Block neutral_mem energy energy_ge column power power_pos mass)
open LatticeChart (Coord unitCoord Input Inside field field_scale)
open ScaleTT (WidthBound)
open HJ.TensorCubic.Window (pol_bound)
variable {S : Finset Site} {c s r : ℝ} {J : ℕ}

open ScaleTT (Mode Frame)
open Bargmann (weight weight_pos)

def rate (i : Mode S) := freq i.1.val.1.val

theorem rate_pos (i : Mode S) : 0 < rate i := LatticeTT.freq_pos (forward_ne i.1.val.1.property)

def quad (b : Frame) (i : Mode S) (a : Fin 2) := b.metricDirection (unitCoord i.1 a)

theorem realize_unit (b : Frame) (hw : Matched b r S) (i : Mode S) (a : Fin 2) :
    Realizes b r (unitCoord i.1 a)
      (packet (tensor i.1.val.1.val (pol i.1.val.1.val i.1.val.2) (TensorForm.shift a)) (rate i)) := by
  have ht := LatticeTT.pol_tt (forward_ne i.1.val.1.property) i.1.val.2
  refine ⟨LatticeTT.tensor_sym _ ht.1 _,LatticeShear.unit_wave _ _,?_,?_⟩
  · rw [ScaleTT.waveMomentum_unit,hw _ i.1.property,field_scale,LatticeShear.unit_wave,
      dual,smul_smul,Real.exp_neg,
      show (Real.exp (2*r))⁻¹ * (Real.exp (2*r) * freq i.1.val.1.val / 2) = rate i/2 by
        unfold rate; field_simp]
    rfl
  · simp only [packet,map_smul,rate]
    rw [stiffness,HJ.background,HJ.curvature,HJ.hessianAt_label,LatticeTT.freq_sq,LatticeLift.packT_tensor]
    exact LatticeTT.potential_hessian _ ht _

/-- No closure, angle separation or lower bound on a frequency ratio is needed. -/
theorem quad_bound (r : ℝ) : ∃ D : ℝ, 0 < D ∧
    ∀ {S : Finset Site} {s c : ℝ} (b : Frame) (u : LatticeChart.Chart S s c),
    Inside s u.t ((r,0,0) : Input S) → Matched b r S → ∀ (i j k : Mode S) (x y z : Fin 2),
    ‖coupled (fun μ => ScaleTT.matrix b u r μ 0) (quad b i x) (quad b j y) (quad b k z)‖ ≤
      Real.exp r/8 * (D*(rate i + rate j + rate k)^2) := by
  obtain ⟨D,hD,h⟩ := vertex_bound
  refine ⟨D,hD,?_⟩
  intro S s c b u hu hw i j k x y z
  have hi := rate_pos i
  have hj := rate_pos j
  have hk := rate_pos k
  have bound (v : Mode S) := pol_bound (forward_ne v.1.val.1.property) v.1.val.2
  rw [quad,quad,quad,mix_matrix b u hu,
    mixed_value (realize_unit b hw i x) (realize_unit b hw j y) (realize_unit b hw k z),
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < Real.exp r/8)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact h _ _ _ _ _ _ _ _ _ _ (bound i) (bound j) (bound k) (by positivity)
    (by change rate i ≤ _; linarith) (by change rate j ≤ _; linarith)
    (by change rate k ≤ _; linarith)

#print axioms realize_unit
#print axioms quad_bound

end ADM.Quantum.TorusCone.Upper
