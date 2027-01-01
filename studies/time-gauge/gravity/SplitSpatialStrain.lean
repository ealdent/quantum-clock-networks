import SplitSpatialTail
import SplitADMShift

/-! # The mixed trace and tensor test cancels the transport derivative -/
noncomputable section
namespace ADM.SplitWick.Domain.Spatial
open TorusSpace SplitADM Grid Wave Filter Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

def traceA : Amplitude := fun a => if a.1 = a.2 then 1 else 0
def unitA (i j : I) : Amplitude := fun a => if a.1 = i then if a.2 = j then 1 else 0 else 0

def strain (X : Vec R) (i j : I) : R :=
  2 * (chart.d i (X j) + chart.d j (X i)) - (if i = j then chart.div X else 0)

theorem polarized_trace (u : R) : polarized traceA u = diagField u := by
  have he : (fun i j => traceA (i,j) • u) = diagField u := by
    funext i j
    simp only [traceA,diagField]
    split <;> simp
  rw [polarized,he,project_eq]
  intro i j
  simp [diagField,eq_comm]

theorem polarized_unit (u : R) (i j : I) {q : Tensor R} (hs : Sym q) :
    pair (polarized (unitA i j) u) q = u * q i j := by
  rw [polarized,project_pair hs]
  simp [pair,unitA,ite_smul,ite_mul]

theorem polarized_add (A B : Amplitude) (u : R) :
    polarized (A+B) u = polarized A u + polarized B u := by
  funext i j
  simp only [polarized,project_at,Pi.add_apply,add_smul,mul_add]
  abel

theorem strain_eq (X : Vec R) (u : R) (i j : I) :
    lie chart X (diagField u) i j - momentumRate chart X (diagField u) i j = strain X i j * u := by
  rw [lie_eq]
  simp only [momentumRate,up,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    strain,act,diagField,jac,transpose,mul_ite,ite_mul,zero_mul,mul_zero,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  split <;> ring

theorem mixed (X : Vec R) (u : R) (i j : I) :
    response X (traceA + unitA i j) u - response X traceA u - response X (unitA i j) u =
      avg (strain X i j * u^2) := by
  have hl (q r : Tensor R) : lie chart X (q + r) = lie chart X q + lie chart X r := by
    rw [lie_eq,lie_eq,lie_eq,flow_add,act_add,add_act]
    abel
  have hs : Sym (diagField u) := by rw [←polarized_trace]; exact project_sym _
  have had : avg (pair (momentumRate chart X (diagField u)) (polarized (unitA i j) u)) +
      avg (pair (diagField u) (lie chart X (polarized (unitA i j) u))) = 0 := by
    rw [←map_add,momentum_lie]
    exact each_density chart X Torus.cell _
  rw [pair_comm,polarized_unit _ _ _ (rate_sym X hs)] at had
  simp only [response,polarized_add,polarized_trace,hl,add_pair,pair_add,map_add]
  rw [polarized_unit _ _ _ (lie_sym chart X _ hs)]
  have he : strain X i j * u ^ 2 =
      u * lie chart X (diagField u) i j - u * momentumRate chart X (diagField u) i j := by
    rw [←mul_sub,strain_eq]
    ring
  rw [he,map_sub]
  linarith

theorem strain_decay {X : Vec R} {B : NormalForm} {v : States}
    (hB : Encodes Cube.scale (shiftData X) B) (hv : v ≠ 0) (hb : BoundedColumn B v)
    (i j : I) {u : ℕ → R} (hu : Escapes u) :
    Tendsto (fun n => avg (strain X i j * u n ^ 2)) atTop (𝓝 0) := by
  have h (A : Amplitude) := response_decay hB hv hb A hu
  simpa only [mixed,sub_zero] using ((h (traceA + unitA i j)).sub (h traceA)).sub (h (unitA i j))

#print axioms polarized_trace
#print axioms polarized_unit
#print axioms polarized_add
#print axioms strain_eq
#print axioms mixed
#print axioms strain_decay
end ADM.SplitWick.Domain.Spatial
