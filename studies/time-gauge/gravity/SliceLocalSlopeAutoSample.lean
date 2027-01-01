import SliceLocalSlopeAutoJet

/-! # Recovering powers of an instantaneous weight from test-domain invariance -/
noncomputable section
namespace ADM.Slice.Local.Slope
open Pair Filter
open LocalWeight (Dom Fixed oneGen pulseGen one_congr)
open Sample.Binary (weights site probe inclined inclined_jet inclined_good inclined_origin
  response pulse_slope coord)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Bool → Frame} {i₀ : Bool} {R A : Surface} {h : ℝ} {Q B : Jet → Op E}
  {k : Fin 3} {K L : Module.End ℂ (Dom F i₀ E)}
  {m : V →L[ℝ] ℝ} {v : E} {Φ Ψ : Dom F i₀ E}
variable {z : Jet}
namespace Auto
variable {f g : Frame} {a : Sensor}

/-- Subtract the commutator for the second frame from the actual commutator. -/
def sample (K : Module.End ℂ (Dom F i₀ E)) (h : ℝ) (a : Sensor) (Φ : Dom F i₀ E) :
    Dom F i₀ E :=
  K (measured a Φ) - measured a (K Φ) -
    (field F i₀ E true h (measured a Φ) - measured a (field F i₀ E true h Φ))

def factor (F : Bool → Frame) (h : ℝ) (a : Sensor) (A : Surface) : ℂ :=
  (-Complex.I * (h:ℂ)) * ((a (normalJet (F false) A) - a (normalJet (F true) A) : ℝ):ℂ)

theorem sample_eq (ha : Acts F i₀ h Q B k K L)
    (hg : Good (Multi.chart F i₀) site A) (a : Sensor) (Φ : Dom F i₀ E) :
    (sample K h a Φ).val A = factor F h a A • Q (jet A 0) (Φ.val A) := by
  have hm (Ψ : Dom F i₀ E) : (measured a Ψ).val A = a (jet A 0) • Ψ.val A := rfl
  simp only [sample,Submodule.coe_sub,Pi.sub_apply,hm,ha.unit _ A hg,
    oneGen,Multi.gen_apply,Submodule.coe_sum,Finset.sum_apply,Sample.post_apply]
  simp only [Fintype.sum_bool,weights,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,field_rule hg,factor,← Complex.coe_smul,
    Complex.ofReal_sub,map_add,map_smul]
  module

def bit (F : Bool → Frame) (i₀ : Bool) (v : E) : Dom F i₀ E :=
  ⟨_,Test.const _ _ v⟩

def iterate (K : Module.End ℂ (Dom F i₀ E)) (h : ℝ) (a : Sensor) : ℕ → E → Dom F i₀ E
  | 0, v => bit F i₀ v
  | n+1, v => sample K h a (iterate K h a n v)

theorem iterate_eq (ha : Acts F i₀ h Q B k K L)
    (hg : Good (Multi.chart F i₀) site A) (a : Sensor) (n : ℕ) (v : E) :
    (iterate K h a n v).val A = factor F h a A ^ n • (Q (jet A 0) ^ n) v := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [iterate,sample_eq ha hg,ih,map_smul,pow_succ',pow_succ',mul_smul]
    rfl

#print axioms sample_eq
#print axioms iterate_eq
end Auto
end ADM.Slice.Local.Slope
