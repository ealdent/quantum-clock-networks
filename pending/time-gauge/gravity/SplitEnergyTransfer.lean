import SplitEnergyPair

/-! # Changing the symmetric regulator of the normal cannot repair the second bracket -/
noncomputable section
namespace ADM.Split.W
open SplitWick TorusSpace Filter SplitADM
open Wave.Cube (Frequency)
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {κ : Type} [DecidableEq κ] [Fintype κ] {A : ℕ → Grid.Op Frequency κ}

def againstNumber (A : ℕ → Grid.Op Frequency κ) (j : ℕ) :=
  (-Complex.I) • (A j * action (probeNumber κ) j - action (probeNumber κ) j * A j)

theorem first_limit {B : Wave.Form Frequency κ} (ha : Wave.Converges A B)
    (u v : Grid.Poly Frequency κ) :
    Tendsto (fun j => Grid.gram u (againstNumber A j v)) atTop
      (𝓝 (-Complex.I * (B u (Energy.full v) - B (Energy.full u) v))) := by
  refine (((ha u (Energy.full v)).sub (ha (Energy.full u) v)).const_mul _).congr' ?_
  filter_upwards [number_stabilizes u,number_stabilizes v] with j hu hv
  rw [againstNumber,LinearMap.smul_apply,Grid.gram_smul_right,LinearMap.sub_apply,
    Module.End.mul_apply,Module.End.mul_apply,Energy.gram_sub,←symmetric (probeNumber κ),hu,hv]

theorem rotation_form (e : Form κ) (u v : Grid.Poly Frequency κ) :
    form (rotation e) u v =
      -Complex.I * (form e u (Energy.full v) - form e (Energy.full u) v) :=
  tendsto_nhds_unique (number_once e u v) (first_limit (converges e) u v)

theorem rotation_transfer {e : Form κ} (ha : Wave.Converges A (form e)) :
    Wave.Converges (againstNumber A) (form (rotation e)) := by
  intro u v
  rw [rotation_form]
  exact first_limit ha u v

theorem rotation_obstruction {f : R} {U : ℕ → Grid.Op Frequency Slot}
    (hf : f ≠ 0) (ha : Wave.Converges U (form (normal f))) (hs : Energy.Symmetric U) :
    Wave.Converges (againstNumber U) (form (rotation (normal f))) ∧
    Tendsto (fun j => (Grid.gram 1 (((-Complex.I) •
      (U j * againstNumber U j - againstNumber U j * U j)) 1)).re) atTop atTop := by
  refine ⟨rotation_transfer ha,
    (tendsto_neg_atBot_atTop.comp (normal_number_escape hf ha hs)).congr' ?_⟩
  refine Eventually.of_forall fun j => ?_
  dsimp only [againstNumber]
  rw [Energy.divided,LinearMap.neg_apply,← neg_one_smul ℂ,Grid.gram_smul_right,
    neg_one_mul,Complex.neg_re]
  rfl

#print axioms againstNumber
#print axioms first_limit
#print axioms rotation_form
#print axioms rotation_transfer
#print axioms rotation_obstruction
end ADM.Split.W
