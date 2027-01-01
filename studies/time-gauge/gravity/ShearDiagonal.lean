import ShearDecay
import ShearGeometryProfile
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Select a rapidly decaying subsequence for any smooth metric law -/
noncomputable section
namespace ADM.Quantum.Shear
open TorusSpace Wheeler HJ Filter MeasureTheory
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

/-- Frequencies in a single shear. -/
structure Frequencies where
  seq : ℕ → ℕ
  incr : StrictMono seq
  first : ∀ j, 2 ≤ seq j

theorem Frequencies.pos (K : Frequencies) (j : ℕ) : 0 < K.seq j :=
  lt_of_lt_of_le (by norm_num) (K.first j)

theorem choose_freq (p : ℕ → ℕ → Prop) (h : ∀ j, ∀ᶠ n in atTop, p j n) :
    ∃ K : Frequencies, ∀ j, p j (K.seq j) := by
  choose b hb using fun j => eventually_atTop.mp (h j)
  let f : ℕ → ℕ := Nat.rec (max 2 (b 0)) (fun j n => max (n+1) (b (j+1)))
  have hmono : StrictMono f := strictMono_nat_of_lt_succ fun j =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left (f j + 1) (b (j+1)))
  have ht (j : ℕ) : 2 ≤ f j := le_trans (le_max_left 2 (b 0)) (hmono.monotone (Nat.zero_le j))
  refine ⟨⟨f,hmono,ht⟩,fun j => hb j _ ?_⟩
  cases j with
  | zero => exact le_max_right _ _
  | succ n => exact le_max_right (f n + 1) _

def gain (j n : ℕ) : ℝ := (n : ℝ) ^ (2*(j+1))

def read (K : Frequencies) (j : ℕ) (z : Q) : ℝ :=
  gain j (K.seq j) * coef (sample z) (K.seq j)

section Measure
local instance : MeasurableSpace Q := VolumeLaw.cylinders

theorem measurable_coef (n : ℕ) : Measurable (fun z => coef (sample z) n) := by
  refine measurable_const.mul (VolumeLaw.measurable_avg (F:=fun z => mode n * sample z) ?_)
  intro x
  simp only [map_mul]
  exact measurable_const.mul (measurable_sample x)

theorem measurable_read (K : Frequencies) (j : ℕ) : Measurable (read K j) :=
  measurable_const.mul (measurable_coef _)

theorem diagonal (μ : Measure Q) [IsFiniteMeasure μ] :
    ∃ K : Frequencies, ∀ᵐ z ∂μ, Tendsto (fun j => read K j z) atTop (𝓝 0) := by
  let E (j n : ℕ) := {z : Q | 1/((j:ℝ)+1) ≤ dist (gain j n * coef (sample z) n) 0}
  have small (j : ℕ) : ∀ᶠ n : ℕ in atTop, μ (E j n) < (2 : ENNReal)⁻¹ ^ j := by
    have h : TendstoInMeasure μ (fun n z => gain j n * coef (sample z) n)
        atTop (fun _ => 0) :=
      tendstoInMeasure_of_tendsto_ae
        (fun n => (measurable_const.mul (measurable_coef n)).aestronglyMeasurable)
        (Eventually.of_forall fun z => rapid (sample z) (j+1))
    exact (tendstoInMeasure_iff_dist.mp h (1/((j:ℝ)+1)) (by positivity)).eventually
      (gt_mem_nhds (pos_iff_ne_zero.mpr (pow_ne_zero j (ENNReal.inv_ne_zero.mpr (by norm_num)))))
  obtain ⟨K,hK⟩ := choose_freq _ small
  have hf : ∑' j, μ (E j (K.seq j)) ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => (hK i).le) ?_
    rw [ENNReal.tsum_geometric_two]
    norm_num
  refine ⟨K,?_⟩
  filter_upwards [ae_eventually_notMem (s:=fun j => E j (K.seq j)) hf] with z hz
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hz,tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)]
    with j hj he'
  exact lt_trans (lt_of_not_ge hj) he'

end Measure
#print axioms choose_freq
#print axioms measurable_coef
#print axioms measurable_read
#print axioms diagonal
end ADM.Quantum.Shear
