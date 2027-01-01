import TorusConeUpperCircular

/-! # The normalized three-creation upper envelope -/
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

def base (r d : ℝ) := Real.exp (2*r)/(2*d^2)

theorem base_pos (r d : ℝ) (h : 0 < d) : 0 < base r d := by
  unfold base
  positivity

theorem distort_sq (b : Frame) (hw : Matched b r S) (i : Mode S) :
    distort b i ^ 2 = base r b.unit * rate i := by
  rw [distort,div_pow,hw _ i.1.property,base,rate]
  ring

theorem normalized (r d : ℝ) (hd : 0 < d) : ∃ D : ℝ, 0 < D ∧
    ∀ {S : Finset Site} {J : ℕ} (b : Frame), b.unit = d → Matched b r S →
    ∀ (ρ : Width) {c : ℝ} (hc : c ≠ 0) (μ : Block S J) (i j k : Mode S),
    μ.val = wave ↑[i,j,k] →
    ‖column b ρ hc r μ‖^2 ≤ D*(rate i + rate j + rate k)^4 / (rate i * rate j * rate k) := by
  obtain ⟨A,hA,h⟩ := quad_bound r
  have hb := base_pos r d hd
  refine ⟨(Real.exp r * A)^2 / (base r d)^3,by positivity,?_⟩
  intro S J b hunit hw ρ c hc μ i j k hμ
  let u := Classical.choice (LatticeChart.chart_exists S r hc)
  have hh := circular_bound b (fun ν => ScaleTT.matrix b u r ν 0) i j k
    (h b u u.near.self_of_nhds hw i j k)
  have hpos := mul_pos (mul_pos (distort_pos b i) (distort_pos b j)) (distort_pos b k)
  have hm := pow_le_pow_left₀ (mul_nonneg hpos.le (norm_nonneg _)) hh 2
  rw [mul_pow _ ‖_‖,mul_pow _ (distort b k),mul_pow _ (distort b j),
    distort_sq b hw,distort_sq b hw,distort_sq b hw,hunit] at hm
  have hi := rate_pos i
  have hj := rate_pos j
  have hk := rate_pos k
  have hnorm : column b ρ hc r μ = ScaleTT.matrix b u r ↑[i,j,k] 0 := by
    rw [TorusForm.column,hμ]
    exact pure_wave b ρ hc u _
  rw [hnorm]
  apply (mul_le_mul_iff_right₀ (show 0 < base r d * rate i * (base r d * rate j) *
    (base r d * rate k) by positivity)).mp
  exact hm.trans_eq (by field_simp)

#print axioms normalized

end ADM.Quantum.TorusCone.Upper
