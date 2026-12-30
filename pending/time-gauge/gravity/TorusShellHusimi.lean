import TorusShellRaw

/-! # A state-independent product bound in the physical Husimi law -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


/-- A normalized radius in each chart block, with arbitrary fixed standing-block centers. -/
def test (d : Site → Plane) (R : Site → ℝ) (S : Finset Site) : Set Labels :=
  {z | ∀ i ∈ S, sqLength (selected b ρ z i - d i) ≤ (R i)^2}

theorem preimage_test (d : Site → Plane) {R : Site → ℝ} (hR : ∀ i, 0 ≤ R i)
    (S : Finset Site) {m : ℝ} (hm : 0 < m) :
    (fun y : Labels => m • y) ⁻¹' test b ρ d R S =
      box posMode (center b m d) (fun i => R i / magnification b m i) S := by
  ext y
  simp only [mem_preimage,test,box,mem_setOf_eq,Metric.mem_closedBall,selected_sq _ _ hm]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [le_div_iff₀' (magnification_pos b hm i)]
  exact sq_le_sq₀ (mul_nonneg (magnification_pos b hm i).le dist_nonneg) (hR i)

theorem test_meas (d : Site → Plane) {R : Site → ℝ} (hR : ∀ i, 0 ≤ R i) (S : Finset Site) :
    MeasurableSet (test b ρ d R S) := by
  have ht := preimage_test b ρ d hR S zero_lt_one
  simp only [one_smul,preimage_id'] at ht
  rw [ht]
  exact box_meas _ (center_meas _ _ _) _ _

/-- The phase space law defined by Packet.husimi on an exact zero-character state. -/
def physical (x : ↥neutral) (h : ℝ) (E : Set Labels) :=
  Packet.husimi x h (E.indicator (fun _ => 1))

theorem physical_eq (x : ↥neutral) (h : ℝ) {E : Set Labels} (hE : MeasurableSet E) :
    physical x h E = prob x.val ((fun y => Real.sqrt h • y) ⁻¹' E) := by
  have hm : Measurable (fun y : Labels => Real.sqrt h • y) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).const_smul _
  rw [physical,Packet.husimi,prob,← integral_indicator (hm hE)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hz : Real.sqrt h • y ∈ E
  · rw [indicator_of_mem hz,indicator_of_mem
      (show y ∈ (fun y : Labels => Real.sqrt h • y) ⁻¹' E from hz),one_mul]
  rw [indicator_of_notMem hz,indicator_of_notMem
    (show y ∉ (fun y : Labels => Real.sqrt h • y) ⁻¹' E from hz),zero_mul]

theorem physical_nonneg (x : ↥neutral) (h : ℝ) {E : Set Labels} (hE : MeasurableSet E) :
    0 ≤ physical x h E := by
  rw [physical_eq x h hE]
  exact prob_nonneg _ _

theorem physical_mono (x : ↥neutral) (h : ℝ) {E F : Set Labels}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hEF : E ⊆ F) :
    physical x h E ≤ physical x h F := by
  rw [physical_eq x h hE,physical_eq x h hF]
  exact prob_mono _ (preimage_mono hEF)

def exponent (h : ℝ) (R : Site → ℝ) (i : Site) :=
  (R i * LatticeAtlas.envelope (idx i 0))^2 / (h * (gain b i)^2)

theorem exponent_eq {h : ℝ} (hh : 0 < h) (R : Site → ℝ) (i : Site) :
    exponent b h R i = (R i / magnification b (Real.sqrt h) i)^2 := by
  rw [exponent,magnification,div_div_eq_mul_div,div_pow,mul_pow (Real.sqrt h),
    Real.sq_sqrt hh.le]

/-- The normalized radius R i corresponds to physical radius
R i times the envelope. Centers may vary arbitrarily across the tested sites. -/
theorem husimi_bound (x : ↥neutral) (hx : ‖x‖ = 1) {h : ℝ} (hh : 0 < h)
    (d : Site → Plane) {R : Site → ℝ} (hR : ∀ i, 0 ≤ R i) (S : Finset Site) :
    physical x h (test b ρ d R S) ≤ ∏ i ∈ S, (1 - Real.exp (-exponent b h R i)) := by
  rw [physical_eq x h (test_meas b ρ d hR S),preimage_test b ρ d hR S (Real.sqrt_pos.mpr hh)]
  have he := product x.val posMode (center_meas b (Real.sqrt h) d) (center_stable b _ _)
    (r:=fun i => R i / magnification b (Real.sqrt h) i)
    (fun i => div_nonneg (hR i) (magnification_pos b (Real.sqrt_pos.mpr hh) i).le) S
  simp only [exponent_eq b hh,Submodule.norm_coe,hx,one_pow,mul_one] at he ⊢
  exact he

#print axioms physical_eq
#print axioms husimi_bound

end ADM.Quantum.AntiWick.Infinite.Shell
