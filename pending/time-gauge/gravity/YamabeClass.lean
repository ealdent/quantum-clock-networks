import YamabeScale

/-! Conformal equivalence ignores the independent scalar field.
Volume one means unit mean in the fixed normalization of the torus. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open ShapeTime
open Half (Positive)
open Filter
open scoped Topology


def Related (z y : Q) : Prop :=
  ∃ u : R, Positive u ∧ (g y).q = (u^4) • (g z).q

variable {z y w : Q}

theorem related_scale {f : R} (hf : Positive f) (h : (g y).q = f • (g z).q) :
    Related z y := ⟨fourthRoot f,root_positive hf,by rw [fourthRoot_pow hf,h]⟩

theorem Related.refl (z : Q) : Related z z := ⟨1,pos_one,by rw [one_pow,one_smul]⟩

theorem Related.symm (h : Related z y) : Related y z := by
  obtain ⟨u,hu,hq⟩ := h
  exact ⟨inv u,inv_pos_field hu,by
    rw [hq,smul_smul,← mul_pow,mul_comm,times_inv hu,one_pow,one_smul]⟩

theorem Related.trans (h : Related z y) (k : Related y w) : Related z w := by
  obtain ⟨u,hu,hq⟩ := h
  obtain ⟨v,hv,hr⟩ := k
  exact ⟨v*u,pos_mul hv hu,by rw [hr,hq,smul_smul,mul_pow]⟩

structure UnitMetric (z : Q) (r : ℝ) : Prop where
  volume : avg (g z).v = 1
  constant : (g z).ric = algebraMap ℝ R r
  sign : r ≤ 0

def Admits (z : Q) : Prop := ∃ y : Q, Related z y ∧ ∃ r : ℝ, UnitMetric y r

theorem Related.admits (h : Related z y) (hz : Admits z) : Admits y := by
  obtain ⟨w,hw,hr⟩ := hz
  exact ⟨w,h.symm.trans hw,hr⟩

theorem Related.iff_admits (h : Related z y) : Admits z ↔ Admits y :=
  ⟨h.admits,h.symm.admits⟩

theorem UnitMetric.admits {r : ℝ} (h : UnitMetric z r) : Admits z :=
  ⟨z,Related.refl z,r,h⟩

theorem UnitMetric.scalar {r : ℝ} (h : UnitMetric z r) : K z = r • (g z).v := by
  rw [K,h.constant,mul_comm,Algebra.smul_def]

theorem UnitMetric.total {r : ℝ} (h : UnitMetric z r) : avg (K z) = r := by
  rw [h.scalar,map_smul,smul_eq_mul,h.volume,mul_one]

theorem eval_const (r : ℝ) (x : Point) : eval x (algebraMap ℝ R r) = r := rfl

#print axioms Related.iff_admits
#print axioms UnitMetric.total
end ADM.Quantum.Yamabe
