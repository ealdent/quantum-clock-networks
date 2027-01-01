import TorusAtlasUnits
import TorusAtlasCanonical

/-! # Window sizes for the physical canonical coefficients of the torus atlas -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Uncertainty
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Real ENNReal
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Wheeler
open LatticeLift LatticeReduced
open LatticeCharge (Site idx)
open LatticeAtlas (Sequence coefficient envelope envelope_pos site)
open TensorForm (Index K vector)
set_option maxHeartbeats 940000
set_option synthInstance.maxSize 2800

def radius (t : ℝ) (i : Index) := t * envelope i

theorem radius_pos {t : ℝ} (ht : 0 < t) (i : Index) : 0 < radius t i :=
  mul_pos ht (envelope_pos i)

private theorem in_window (x : Sequence) {t : ℝ} (h : ‖x‖ < t) (i : Index) :
    |coefficient x i| < radius t i := by
  rw [coefficient,abs_mul,abs_of_pos (envelope_pos _),radius,mul_comm t]
  exact mul_lt_mul_of_pos_left ((x.norm_coe_le_norm i).trans_lt h) (envelope_pos i)

theorem chart_widths {s t : ℝ} {d : State} (h : Ball s t d) (i : Index) :
    |coefficient d.2.1.2 i| < radius t i ∧ |coefficient d.2.2.2 i| < radius t i :=
  ⟨in_window _ h.old.x i,in_window _ h.old.p i⟩

/-- A unit physical translation of a single standing mode, in Banach coordinates. -/
def direction (i : Index) : State := (0,wave (site i) i.2.2,0)

theorem direction_selects (x : Coord) (i : Index) :
    coordPair x (direction i).2.1 = coefficient x.2 i := by
  simp [direction,coordPair,wave,LatticeAtlas.modePair,tone_coeff,mul_ite,site,idx]
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    exact if_neg hj

theorem canonical_pair {s c : ℝ} (u : Atlas s c) {d : State} (hd : Ball s u.t d)
    (i : Index) :
    pairing (vector i) (packT (u.X d)) = coefficient d.2.1.2 i ∧
    Real.exp (2*d.1) * pairing (vector i) (packT (u.P d)) = coefficient d.2.2.2 i ∧
    u.liouville d (direction i) - c * dVol (u.z d) (u.tangent d (direction i)) =
      coefficient d.2.2.2 i := by
  refine ⟨?_,?_,?_⟩
  · rw [u.X_eq hd,frame_read]
  · rw [u.readP hd,Real.exp_neg,← mul_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne',one_mul]
  rw [u.pullback hd,direction_selects,show (direction i).1 = 0 from rfl,zero_mul,add_zero]
  ring

theorem envelope_sum : Summable envelope := by
  refine Summable.of_nonneg_of_le (fun i => (envelope_pos i).le) ?_ LatticeAtlas.budget_sum
  intro i
  have h₁ : 0 ≤ LatticeAtlas.length i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h₂ : 1 ≤ 2*(K i)^2 := by nlinarith [TensorForm.K_ge_one i]
  refine (Real.exp_le_exp.mpr (show -(LatticeAtlas.length i + K i) ≤ 1-K i by linarith)).trans ?_
  exact le_mul_of_one_le_left (Real.exp_pos _).le h₂

theorem radius_vanishes (t : ℝ) : Tendsto (radius t) cofinite (𝓝 0) := by
  simpa only [mul_zero] using envelope_sum.tendsto_cofinite_zero.const_mul t

theorem radius_high {ι : Type*} {l : Filter ι} {i : ι → Index} (t : ℝ)
    (hi : Tendsto (fun n => K (i n)) l atTop) :
    Tendsto (fun n => radius t (i n)) l (𝓝 0) := by
  have hm : Tendsto (fun n => LatticeAtlas.length (i n) + K (i n)) l atTop := by
    refine tendsto_atTop_mono (fun n => le_add_of_nonneg_left ?_) hi
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)
  simpa only [mul_zero] using he.const_mul t

#print axioms chart_widths
#print axioms canonical_pair
#print axioms radius_vanishes
#print axioms radius_high
end ADM.Quantum.TorusAtlas.Uncertainty
