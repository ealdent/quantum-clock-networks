import GowdySingleGammaTail

/-! # The actual geometric operator on the launch state -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Operator.Spectrum Renorm

theorem gamma_term_dual (A : Prescription) (S : Finset ℕ) (r : ℝ) (w : Modes) (i : ℕ) :
    ⟪gen w,gammaTerm A S r i⟫_ℂ = ⟪A.term w i,(prepared S r).val⟫_ℂ := by
  rw [gammaTerm,slot_apply,gen,inner_fill_right,Prescription.term,localAct,slot_apply]
  have hf := inner_fill (pack w) (rings S r) i (siteEnergy (A.F i) (A.c i) (w.val i))
    ((rings S r).val i)
  rw [fill_self] at hf
  change _ = ⟪_,ket (rings S r)⟫_ℂ
  rw [hf]
  congr 1
  change ⟪coherent (w.val i),_⟫_ℂ = _
  by_cases hi : i ∈ S
  · rw [if_pos hi,active hi,ring_dual]
  rw [if_neg hi,inactive hi,←coherent_origin,siteEnergy_symmetric]

def gammaAction (A : Prescription) (S : Finset ℕ) (r : ℝ) :=
  quiet A S r + ∑ i ∈ S, gammaTerm A S r i

theorem gamma_graph (A : Prescription) (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ((prepared S r).val,gammaAction A S r) ∈ A.graph := by
  rw [full_graph_iff]
  intro w
  have he := (tendsto_const_nhds (x:=gen w)).inner (𝕜:=ℂ)
    (gamma_series A S hr).tendsto_sum_nat
  have ht := (A.act_limit w).inner (𝕜:=ℂ) (tendsto_const_nhds (x:=(prepared S r).val))
  refine tendsto_nhds_unique he (ht.congr' ?_)
  filter_upwards with n
  simp only [inner_sum,sum_inner,gamma_term_dual]

theorem gamma_equal (A : Prescription) (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) {y : fixed}
    (hy : (prepared S r,y) ∈ A.metricMean.graph) :
    period • y.val = gammaAction A S r := by
  rw [A.metric_graph,A.physical_graph,A.mem_physicalGraph] at hy
  change ((prepared S r).val,period • y.val) ∈ A.graph at hy
  exact sub_eq_zero.mp (A.graph_zero _ (A.graph.sub_mem hy (gamma_graph A S hr))
    (sub_self _))

def principal (A : Prescription) (S : Finset ℕ) : ℝ := ∑ i ∈ S, (A.F i).pp

def fluctBound (A : Prescription) (S : Finset ℕ) :=
  quietBound A S + ∑ i ∈ S, ringUncertainty (A.F i) (A.c i)

theorem gamma_term_error (A : Prescription) {S : Finset ℕ} {r : ℝ} (hr : 1 ≤ r)
    {i : ℕ} (hi : i ∈ S) :
    ‖gammaTerm A S r i - (↑(r^2 * (A.F i).pp):ℂ) • (prepared S r).val‖ ≤
      ringUncertainty (A.F i) (A.c i) * (r*Real.sqrt r) := by
  have e : (prepared S r).val = slot (rings S r) i (ringState r) := by
    rw [←active hi,slot_self]; rfl
  rw [gammaTerm,if_pos hi,e,←map_smul,←map_sub,ring_slot_unit S hr]
  exact ring_energy_bound _ _ hr

theorem gamma_error (A : Prescription) (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ‖gammaAction A S r - (↑(r^2 * principal A S):ℂ) • (prepared S r).val‖ ≤
      fluctBound A S * (r*Real.sqrt r) := by
  rw [gammaAction,principal,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_smul,
    add_sub_assoc,←Finset.sum_sub_distrib,fluctBound,add_mul,Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun _ hi => gamma_term_error A hr hi))))
  have hb := quiet_bound A S hr
  exact hb.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hb)
    (one_le_mul_of_one_le_of_one_le hr (Real.one_le_sqrt.mpr hr)))

#print axioms gamma_graph
#print axioms gamma_equal
#print axioms gamma_error

end ADM.Gowdy.Single
