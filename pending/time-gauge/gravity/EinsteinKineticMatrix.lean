import EinsteinVertexMixed

/-! Matrix identities and spatially controlled first variations.
The multiplication is the same full-index contraction as in ADM. -/
noncomputable section
namespace ADM.Quantum.EinsteinKinetic
open EinsteinVertex TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

def T (t : ℝ) : R := algebraMap ℝ R t

@[simp] theorem T_zero : T 0 = 0 := map_zero _
@[simp] theorem T_one : T 1 = 1 := map_one _

theorem T_jet : JetVariation T 1 := by
  simpa only [T,zero_add,Algebra.smul_def,mul_one] using JetVariation.line (0:R) 1

theorem T_square_jet : JetVariation (fun t => T t ^ 2) 0 := by
  simpa only [T_zero,pow_two,mul_zero,zero_mul,zero_add] using T_jet.mul T_jet

theorem T_scale (t : ℝ) (A : Tensor R) : t • A = T t • A := tensor_cast t A

theorem T_scaleR (t : ℝ) (a : R) : t • a = T t * a := Algebra.smul_def _ _

def sixth : R := T (1/6)

theorem sixth_spec : 6 * sixth = 1 := by
  simpa only [sixth,T,map_mul,map_ofNat,map_one] using
    congrArg (algebraMap ℝ R) (show (6:ℝ)*(1/6) = 1 by norm_num)

theorem half_spec : 2 * half R = 1 := two_half

theorem trace_add (A B : Tensor R) : diag (A+B) = diag A + diag B := by
  simp only [diag,Pi.add_apply,sum_add_distrib]

theorem trace_sub (A B : Tensor R) : diag (A-B) = diag A - diag B := by
  simp only [diag,Pi.sub_apply,sum_sub_distrib]

theorem trace_mul (a : R) (A : Tensor R) : diag (a • A) = a * diag A := by
  simp only [diag,Pi.smul_apply,smul_eq_mul,mul_sum]

theorem trace_neg (A : Tensor R) : diag (-A) = -diag A := by
  simp only [diag,Pi.neg_apply,sum_neg_distrib]

theorem trace_cycle (A B : Tensor R) : diag (act A B) = diag (act B A) := by
  simp only [diag,act]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem trace_rotate (A B C : Tensor R) :
    diag (act A (act B C)) = diag (act B (act C A)) := by
  rw [trace_cycle A,act_assoc]

theorem trace_pair (A B : Tensor R) (hs : Sym A) : diag (act A B) = pair A B := by
  simp only [diag,act,pair]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]

theorem trace_delta : diag (delta : Tensor R) = 3 := by
  norm_num [diag,delta,Fin.sum_univ_three]

theorem zero_trace {A : Tensor R} (h : PhysicalTT A) : diag A = 0 := by
  rw [← pair_delta,h.traceFree]

/-- Uniform t derivative together with all finite spatial derivatives. -/
def MatJet (A : ℝ → Tensor R) (a : Tensor R) : Prop :=
  ∀ i j, JetVariation (fun t => A t i j) (a i j)

namespace MatJet
variable {A B : ℝ → Tensor R} {a b : Tensor R} {F : ℝ → R} {f : R}

theorem const (a : Tensor R) : MatJet (fun _ => a) 0 := fun _ _ => JetVariation.const _

theorem add (h : MatJet A a) (k : MatJet B b) :
    MatJet (fun t => A t + B t) (a+b) := fun i j => (h i j).add (k i j)

theorem sub (h : MatJet A a) (k : MatJet B b) :
    MatJet (fun t => A t - B t) (a-b) := fun i j => (h i j).sub (k i j)

theorem scale (h : MatJet A a) (k : JetVariation F f) :
    MatJet (fun t => F t • A t) (f • A 0 + F 0 • a) := fun i j => k.mul (h i j)

theorem left (h : MatJet A a) (r : R) :
    MatJet (fun t => r • A t) (r • a) := by
  simpa only [zero_smul,zero_add] using h.scale (JetVariation.const r)

theorem time (h : MatJet A a) :
    MatJet (fun t => T t • A t) (A 0) := by
  simpa only [T_zero,zero_smul,add_zero,one_smul] using h.scale T_jet

theorem mul (h : MatJet A a) (k : MatJet B b) :
    MatJet (fun t => act (A t) (B t)) (act a (B 0) + act (A 0) b) := by
  intro i j
  simp only [act,Pi.add_apply,← sum_add_distrib]
  apply jet_sum
  exact fun l => (h i l).mul (k l j)

theorem trace (h : MatJet A a) : JetVariation (fun t => diag (A t)) (diag a) :=
  jet_sum (fun i => h i i)

end MatJet
#print axioms trace_cycle
#print axioms MatJet.mul
#print axioms MatJet.trace
end ADM.Quantum.EinsteinKinetic
