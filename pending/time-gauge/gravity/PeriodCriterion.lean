import FluxSectors
import TorusExact

/-! The period matrix can be computed by taking nine ordinary averages.
The obstruction survives removing all singular spatial geometries. -/
noncomputable section
open Electric FieldTest Matrix
namespace TorusSpace

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

def periods (e : chart.Triad) : Periods :=
  Matrix.of fun i => ![avg (e.1.val i), avg (e.2.1.val i), avg (e.2.2.val i)]

theorem exact_uniform (F : chart.Flux) (v : Point) :
    chart.Exact (F - uniform v) ↔ ∀ i, avg (F.val i) = v i := by
  rw [exact_iff]
  simp only [Submodule.coe_sub, Pi.sub_apply, map_sub, uniform, avg_scalar, sub_eq_zero]

theorem mem_sector (e : chart.Triad) (B : Periods) : e ∈ sector B ↔ periods e = B := by
  change (chart.Exact (e.1 - uniform fun i => B i 0) ∧
      chart.Exact (e.2.1 - uniform fun i => B i 1) ∧
      chart.Exact (e.2.2 - uniform fun i => B i 2)) ↔ _
  rw [exact_uniform, exact_uniform, exact_uniform]
  constructor
  · rintro ⟨a,b,c⟩
    ext i j
    fin_cases j
    · exact a i
    · exact b i
    · exact c i
  · intro h
    subst B
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem unchanged (e b : chart.Triad) (hb : chart.ExactFrame b) (t : ℝ) :
    periods (e + t • b) = periods e :=
  (mem_sector _ _).mp (sector_line _ ((mem_sector e _).mpr rfl) hb t)

theorem conserved (e : chart.Triad) (X : Vec R) (f : R) (t : ℝ) :
    periods (e + t • (chart.spatial X).ev e) = periods e ∧
    periods (e + t • (chart.normal f).ev e) = periods e :=
  ⟨unchanged e _ (chart.exact_spatial X e) t, unchanged e _ (chart.exact_normal f e) t⟩

def regular (e : chart.Triad) : Prop := ∀ x, eval x (chart.det e) ≠ 0

theorem regular_ground {B : Periods} (h : B.det ≠ 0) : regular (ground B) := by
  intro x
  rwa [ground_det, eval_scalar]

theorem regular_criterion (B : Periods) :
    (∃ T, integral.VolumeClock {e | periods e = B ∧ regular e} T) ↔ B.det = 0 := by
  constructor
  · rintro ⟨T,hT⟩
    by_contra hB
    exact hB (necessary hT B ⟨(mem_sector _ _).mp (ground_mem B), regular_ground hB⟩)
  · intro hB
    obtain ⟨T,hT⟩ := (sector_iff B).mpr hB
    exact ⟨T,fun e he => hT e ((mem_sector _ _).mpr he.1)⟩

#print axioms mem_sector
#print axioms conserved
#print axioms regular_criterion
end TorusSpace
