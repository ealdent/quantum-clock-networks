import YamabeMinimum

/-! A unique normalized metric, whenever the class admits one. The
selected scalar field will have no significance. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


variable {y z : Q} {r : ℝ}

def canonical (z : Q) : Q := by
  classical
  exact if h : Admits z then h.choose else z

theorem canonical_spec (hz : Admits z) :
    Related z (canonical z) ∧ ∃ r : ℝ, UnitMetric (canonical z) r := by
  rw [canonical,dif_pos hz]
  exact hz.choose_spec

theorem canonical_eq (hy : UnitMetric y r) (h : Related z y) : g (canonical z) = g y := by
  obtain ⟨h₁,_,h₂⟩ := canonical_spec (h.symm.admits hy.admits)
  exact ShapeTime.g_ext (hy.unique h₂ (h.symm.trans h₁))

theorem Related.canonical_metric (h : Related z y) (hz : Admits z) :
    g (canonical y) = g (canonical z) := by
  obtain ⟨h₁,_,h₂⟩ := canonical_spec hz
  exact canonical_eq h₂ (h.symm.trans h₁)

def reference (z : Q) := ShapeTime.sigma (canonical z)

theorem reference_pos (z : Q) : Positive (reference z) := ShapeTime.sigma_pos _

theorem reference_sq (z : Q) : reference z ^ 2 = (g (canonical z)).v :=
  ShapeTime.sigma_square _

theorem reference_unit (hz : Admits z) : avg (reference z * reference z) = 1 := by
  obtain ⟨_,_,h⟩ := canonical_spec hz
  rw [← sq,reference_sq,h.volume]

theorem sigma_eq {w : Q} (h : (g y).v = (g w).v) :
    ShapeTime.sigma y = ShapeTime.sigma w := by
  apply eval_ext
  intro x
  apply (sq_eq_sq₀ (ShapeTime.sigma_pos y x).le (ShapeTime.sigma_pos w x).le).mp
  rw [← map_pow,← map_pow,ShapeTime.sigma_square,ShapeTime.sigma_square,h]

theorem reference_eq (hy : UnitMetric y r) (h : Related z y) :
    reference z = ShapeTime.sigma y := sigma_eq (by rw [canonical_eq hy h])

theorem Related.reference_fixed (h : Related z y) (hz : Admits z) :
    reference y = reference z := sigma_eq (by rw [h.canonical_metric hz])

theorem reference_shape (hz : Admits z) {f : R} (hf : Positive f) (hq : (g y).q = f • (g z).q) :
    reference y = reference z := (related_scale hf hq).reference_fixed hz

theorem reference_run (hz : Admits z) (r : ℝ) (T : R) :
    reference (ShapeTime.run r z T) = reference z :=
  reference_shape hz (ShapeTime.exp_pos ((4*r/3) • T)) rfl

theorem run_admits (hz : Admits z) (r : ℝ) (T : R) : Admits (ShapeTime.run r z T) :=
  (related_scale (y:=ShapeTime.run r z T) (z:=z) (ShapeTime.exp_pos ((4*r/3) • T)) rfl).admits hz

/-- The only external hypothesis needed to cover all smooth configurations.
It is not used for classes with an explicit witness. -/
def GlobalExistence : Prop := ∀ z : Q, Admits z

#print axioms canonical_eq
#print axioms Related.canonical_metric
#print axioms reference_unit
#print axioms reference_shape
end ADM.Quantum.Yamabe
