import RetardedTrace

/-! # Recovering the scaled contravariant metric by response probes -/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


def third (u : Interaction) (Λ : ℝ) (a b f : R) : Wave :=
  difference u Λ 1 1 1 a b f 1

theorem third_eq (u : Interaction) (Λ : ℝ) (a b f : R) :
    third u Λ a b f = atom (c f * density 1 a b 1 1) := by
  rw [third,polarization,one_mul,one_mul]
  apply congrArg atom
  rw [density,density,c_one]
  ring

theorem frame (x : Point) (i : I) :
    ∃ a : R, ∀ j : I, eval x (chart.d j a) = if j=i then 1 else 0 := by
  refine ⟨eval x (cs i) • sn i - eval x (sn i) • cs i,fun j => ?_⟩
  rw [map_sub,Derivation.map_smul,Derivation.map_smul,d_sn,d_cs]
  by_cases e : j=i
  · rw [if_pos e,if_pos e,if_pos e,map_sub,map_smul,map_smul,map_neg,smul_eq_mul,smul_eq_mul]
    have t := congrArg (eval x) (circle i)
    rw [map_add,map_pow,map_pow,map_one] at t
    linear_combination t
  · rw [if_neg e,if_neg e,if_neg e,smul_zero,smul_zero,sub_zero,map_zero]

theorem entry (z : Q) (x : Point) (i j : I) (a b : R)
    (ha : ∀ k : I, eval x (chart.d k a) = if k=j then 1 else 0)
    (hb : ∀ k : I, eval x (chart.d k b) = if k=i then 1 else 0) :
    eval x (chart.dir ((g z).metricShift 1 a) b) = eval x ((g z).b i j) := by
  simp [Electric.Chart.dir,Metric.metricShift,applyVec,Metric.wedge,grad,
    Derivation.map_one_eq_zero,ha,hb]

def tensor (z : Q) (x : Point) : Tensor ℝ :=
  fun i j => size (scale z x) (field z x) * eval x ((g z).b i j)

theorem third_detects {u : Interaction} {Λ : ℝ} {z t : Q}
    (h : ∀ a b f, (third u Λ a b f).val z = (third u Λ a b f).val t) (x : Point) :
    tensor z x = tensor t x := by
  simp only [third_eq] at h
  funext i j
  obtain ⟨a,ha⟩ := frame x j
  obtain ⟨b,hb⟩ := frame x i
  have e := congrArg (eval x) (localize (h a b))
  rw [density_at,density_at,entry z x i j a b ha hb,entry t x i j a b ha hb,map_one] at e
  unfold tensor size scale field
  linear_combination e/2

#print axioms frame
#print axioms entry
#print axioms third_detects
end ADM.Quantum.Retarded
