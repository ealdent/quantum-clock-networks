import SplitSemiADM

/-! # Smeared field velocities from the same divided commutators -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM (Slot)
open Repeat (End Fock)
open Moment (CellPoly)
open FiniteCut MvPolynomial
open SplitWick.Wave.Cube (Frequency)
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
variable {d : ℕ → ℝ}
open SplitADM

def directionAt (c : E) (x : Data) := bundle (slope c x true) (-(slope c x false))

theorem response (e c : E) (x : Data) :
    HasDerivAt (fun t : ℝ => gen e (x + t • directionAt c x)) (pb e c x) 0 := by
  have neg (A B : Tensor R) : pair A (-B) = -pair A B := by
    rw [←zero_sub B,pair_sub,pair_zero,zero_sub]
  rw [pb_eq,sub_eq_add_neg,←neg]
  exact gen_derivative e x _ _

theorem Small.response_limit (hd : Small d) (x : Data) (e c : E) (v : CellPoly) :
    Tendsto (fun j => action d x (.fork (.leaf e) (.leaf c)) j v) atTop
      (𝓝 (((deriv (fun t : ℝ => gen e (x + t • directionAt c x)) 0 : ℝ) : ℂ) • Finite.embed v)) := by
  rw [(response e c x).deriv]
  exact hd.value x _ v

/-- Measuring a spatial field uses a smooth test function. -/
def readQ (g : R) (i k : I) : E := .mul (.coeff g) (SplitADM.q i k)
def readP (g : R) (i k : I) : E := .mul (.coeff g) (SplitADM.p i k)

theorem responseQ (g : R) (i k : I) (c : E) (x : Data) :
    pb (readQ g i k) c x = avg (g * project (slope c x true) i k) := by
  have h := response (readQ g i k) c x
  change HasDerivAt (fun t : ℝ => avg (g * metric (x + t • directionAt c x) i k)) _ 0 at h
  simp only [directionAt,metric_line,Pi.add_apply,Pi.smul_apply,mul_add,mul_smul_comm,
    map_add,map_smul,smul_eq_mul] at h
  exact h.unique (by simpa only [id_eq,one_mul] using
    (((hasDerivAt_id (0:ℝ)).mul_const (avg (g * project (slope c x true) i k))).const_add
      (avg (g * metric x i k))))

theorem responseP (g : R) (i k : I) (c : E) (x : Data) :
    pb (readP g i k) c x = avg (g * project (-(slope c x false)) i k) := by
  have h := response (readP g i k) c x
  change HasDerivAt (fun t : ℝ => avg (g * momentum (x + t • directionAt c x) i k)) _ 0 at h
  simp only [directionAt,momentum_line,Pi.add_apply,Pi.smul_apply,mul_add,mul_smul_comm,
    map_add,map_smul,smul_eq_mul] at h
  exact h.unique (by simpa only [id_eq,one_mul] using
    (((hasDerivAt_id (0:ℝ)).mul_const (avg (g * project (-(slope c x false)) i k))).const_add
      (avg (g * momentum x i k))))

theorem Small.metric_normal (hd : Small d) (v : CellPoly) (x : Data) (f g : R) (i k : I) :
    Tendsto (fun j => action d x (.fork (.leaf (readQ g i k)) (C f)) j v) atTop
      (𝓝 ((avg (g * qdot (metric x) (momentum x) f i k):ℂ) • Finite.embed v)) := by
  have h := responseQ g i k (normal f) x
  rw [normal_velocity,project_eq (qdot_sym (metric_sym x) (momentum_sym x) f)] at h
  rw [←h]
  exact hd.value x _ v

theorem Small.fields_shift (hd : Small d) (v : CellPoly) (x : Data) (X : Vec R) (g : R) (i k : I) :
    Tendsto (fun j => action d x (.fork (.leaf (readQ g i k)) (D X)) j v) atTop
      (𝓝 ((avg (g * ADM.lie chart X (metric x) i k):ℂ) • Finite.embed v)) ∧
    Tendsto (fun j => action d x (.fork (.leaf (readP g i k)) (D X)) j v) atTop
      (𝓝 ((avg (g * momentumRate chart X (momentum x) i k):ℂ) • Finite.embed v)) := by
  have h := responseQ g i k (shift X) x
  have h' := responseP g i k (shift X) x
  rw [shift_p,project_eq (lie_sym chart X _ (metric_sym x))] at h
  rw [shift_q,neg_neg,project_eq (rate_sym X (momentum_sym x))] at h'
  rw [←h,←h']
  exact ⟨hd.value x _ v,hd.value x _ v⟩

#print axioms response
#print axioms Small.response_limit
#print axioms responseQ
#print axioms responseP
#print axioms Small.metric_normal
#print axioms Small.fields_shift

end ADM.Split.Semi
