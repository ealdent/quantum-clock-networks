import TorusGravitonSurveyCluster
import TorusGravitonArray
import TorusGravitonCentralBuilt
import TorusGravitonQuadrature

/-! # One array of disjoint probes for the primary and amplified channels -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open LatticeCharge (Site)
open AntiWick.Infinite (End)
open Sample (Hilbert ev raw)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

/-- The wedge channel and the twelve tagged polarization groups use separate sites. -/
def meter (n m : ℕ) : Option Probe → End
  | none => phaseMeter m
  | some j => quadrature (collective (group n j) (fun i => Edge.tap j.2 • down i n))

abbrev Record (l : ℕ) := ArrayMeter.Outcome (Option Probe) l

def primary {l : ℕ} (r : Record l) (j : Tag) : ℂ :=
  Complex.mk (raw l (r (some (j,0)))) (raw l (r (some (j,1))))

def secondary {l : ℕ} (m : ℕ) (r : Record l) : ℝ := amplifier m * raw l (r none)

theorem meter_sa (n m : ℕ) (j : Option Probe) : IsSelfAdjoint (meter n m j) := by
  cases j with
  | none => exact phaseMeter_sa m
  | some j => exact quadrature_sa _

private theorem tap_norm (i : Site) (n : ℕ) (p : Fin 2) :
    ‖Edge.tap p • down i n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [ContinuousLinearMap.smul_apply,norm_smul,Edge.tap_unit,one_mul]
  exact (down i n).le_of_opNorm_le (down_norm i n) y

theorem meter_norm (n m : ℕ) (j : Option Probe) : ‖meter n m j‖ ≤ 1 := by
  cases j with
  | none => exact phaseMeter_norm m
  | some j => exact quadrature_norm (collective_norm _ _ fun i _ => tap_norm i n j.2)

theorem meter_built (n m : ℕ) (j : Probe) :
    Central.Built (group n j) (meter n m (some j)) :=
  (Central.built_collective (group n j) (fun i => Edge.tap j.2 • down i n)
    fun _ hi => (Central.built_down hi n).smul _).quadrature

theorem meter_commute (n m : ℕ) :
    Pairwise (fun j k => Commute (meter n m j) (meter n m k)) := by
  rintro (_|j) (_|k) h
  · exact (h rfl).elim
  · exact Central.phaseMeter_commute (meter_built n m k).supported (group_wedge n m k).symm
  · exact (Central.phaseMeter_commute (meter_built n m j).supported (group_wedge n m j).symm).symm
  · exact (meter_built n m j).commutes (meter_built n m k).supported
      (group_disjoint n fun he => h (congrArg some he))

theorem meter_povm (n m l : ℕ) :
    Sample.IsPOVM (fun k => ArrayMeter.measurement (meter n m) l
      ((Fintype.equivFin (Record l)).symm k)) :=
  ArrayMeter.povm (meter_sa n m) (meter_norm n m) (meter_commute n m) l

theorem probe_bound {n : ℕ} (hn : 0 < n) (m : ℕ) {x : Hilbert} (hx : ‖x‖ = 1)
    {z : ℂ} {ε : ℝ} (j : Probe) (h : ∀ i ∈ group n j, ‖down i n x - z • x‖ ≤ ε) :
    ‖meter n m (some j) x - ((Edge.tap j.2 * z).re:ℂ) • x‖^2 ≤ ε^2 + 1/(2*(n:ℝ)) := by
  have hg : (group n j).Nonempty := Finset.card_pos.mp (by rw [group_card]; exact hn)
  let A (i : Site) := Edge.tap j.2 • down i n
  have hc (i : Site) (_ : i ∈ group n j) (k : Site) (_ : k ∈ group n j) (hne : i ≠ k) :
      Commute (A i) (A k).adjoint := by
    rw [show A k = Edge.tap j.2 • down k n from rfl,map_smulₛₗ]
    exact (Central.scale_comm (Central.scale_comm (down_commute hne n n) _).symm _).symm
  have hr (i : Site) (hi : i ∈ group n j) :
      ‖A i x - (Edge.tap j.2 * z) • x‖ ≤ ε := by
    dsimp only [A]
    rw [ContinuousLinearMap.smul_apply,mul_smul,← smul_sub,norm_smul,Edge.tap_unit,one_mul]
    exact h i hi
  have hu := average_cost (B:=A) (f:=fun _ => Edge.tap j.2 * z) hg hx
    (fun i _ => tap_norm i n j.2) hc hr
  rw [mean_const hg,group_card,show (n:ℝ)⁻¹ / 2 = 1/(2*(n:ℝ)) by
    rw [mul_comm,← div_div,one_div]] at hu
  exact hu

#print axioms meter_sa
#print axioms meter_norm
#print axioms meter_built
#print axioms meter_commute
#print axioms meter_povm
#print axioms probe_bound

end ADM.Quantum.Osgood.Pair.Survey
