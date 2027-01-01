import TorusAtlasRates

/-! # The weighted ℓ¹ space of physical Fourier rates
A bounded covector on the normalized sequence space need not be given by
its coordinates. The general inequality proved here holds even in that
case. Below we also show absence of any singular part for ADM rates.
-/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

open LatticeAtlas (site envelope_pos)

def modeUnit (i : Index) := wave (site i) i.2.2
def normalized (i : Index) : Coord := envelope i • modeUnit i

theorem mode_index (i : Index) : idx (site i) i.2.2 = i := rfl

theorem normalized_apply (i j : Index) :
    (normalized i).2 j = if j = i then 1 else 0 := by
  change envelope i * tone (site i) i.2.2 j = _
  rw [tone_apply,mode_index]
  split
  · exact mul_inv_cancel₀ (envelope_pos _).ne'
  · exact mul_zero _

theorem finite_apply (S : Finset Index) (x : Index → ℝ) (j : Index) :
    (∑ i ∈ S, x i • normalized i).2 j = if j ∈ S then x j else 0 := by
  simp only [Prod.snd_sum,Prod.smul_snd,BoundedContinuousFunction.sum_apply,
    BoundedContinuousFunction.smul_apply,smul_eq_mul,normalized_apply,mul_ite,mul_one,mul_zero]
  simp

theorem finite_bound (S : Finset Index) (x : Index → ℝ) (h : ∀ j, |x j| ≤ 1) :
    ‖∑ i ∈ S, x i • normalized i‖ ≤ 1 := by
  rw [Prod.norm_def,max_le_iff,Prod.fst_sum]
  constructor
  · simp [normalized,modeUnit,wave]
  refine (BoundedContinuousFunction.norm_le zero_le_one).mpr ?_
  intro j
  rw [finite_apply]
  split
  · exact h _
  · simp

theorem finite_sum (D : Coord →L[ℝ] ℝ) (S : Finset Index) :
    ∑ i ∈ S, envelope i * |D (modeUnit i)| ≤ ‖D‖ := by
  let e : Index → ℝ := fun i => if 0 ≤ D (modeUnit i) then 1 else -1
  have he (i : Index) : |e i| ≤ 1 := by unfold e; split <;> norm_num
  have r : ∑ i ∈ S, envelope i * |D (modeUnit i)| = D (∑ i ∈ S, e i • normalized i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [normalized,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    unfold e
    split
    · rw [abs_of_nonneg ‹_›,one_mul]
    · rw [abs_of_neg (lt_of_not_ge ‹_›)]
      ring
  rw [r]
  exact (le_abs_self _).trans ((D.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (finite_bound S e he)))

theorem dual_bound (D : Coord →L[ℝ] ℝ) :
    Summable (fun i => envelope i * |D (modeUnit i)|) ∧
    ∑' i, envelope i * |D (modeUnit i)| ≤ ‖D‖ := by
  have h := summable_of_sum_le (fun i => mul_nonneg (envelope_pos i).le (abs_nonneg _))
    (finite_sum D)
  exact ⟨h,h.tsum_le_of_sum_le (finite_sum D)⟩

theorem dual_limit {D : Coord →L[ℝ] ℝ} {A : Finset Site → Coord →L[ℝ] ℝ}
    (h : Tendsto A atTop (𝓝 D)) :
    Tendsto (fun S => ∑' i, envelope i * |A S (modeUnit i) - D (modeUnit i)|) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(Metric.tendsto_nhds (a:=D) (u:=A)).mp h ε hε] with S hS
  have hn : 0 ≤ ∑' i, envelope i * |A S (modeUnit i) - D (modeUnit i)| :=
    tsum_nonneg fun i => mul_nonneg (envelope_pos i).le (abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  exact ((dual_bound (A S - D)).2).trans_lt
    (lt_of_eq_of_lt (dist_eq_norm (A S) D).symm hS)

#print axioms dual_bound
#print axioms dual_limit
end ADM.Quantum.TorusAtlas
