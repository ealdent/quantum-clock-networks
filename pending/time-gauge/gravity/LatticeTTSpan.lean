import LatticeTTNorm
import VariationCell

/-! Algebraic span of actual smooth real TT fields. Relations between
generators, such as phase and antipodal redundancies, are inherited from
the fields. -/
noncomputable section
namespace ADM.Quantum.LatticeTT
open TorusSpace Wheeler
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

variable {p : Lattice} {A : Tensor ℝ}

def modeSpace : Submodule ℝ (Fields J) :=
  Submodule.span ℝ {v | ∃ p A r, p ≠ 0 ∧ TT p A ∧ v = mode p A r}

def standing (hp : p ≠ 0) (h : TT p A) (r : ℝ) : modeSpace :=
  ⟨mode p A r, Submodule.subset_span ⟨p,A,r,hp,h,rfl⟩⟩

@[simp] theorem standing_val (hp : p ≠ 0) (h : TT p A) (r : ℝ) :
    (standing hp h r).val = mode p A r := rfl

theorem mode_induction {P : modeSpace → Prop}
    (step : ∀ {p A} (hp : p ≠ 0) (h : TT p A) r, P (standing hp h r))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (a : ℝ) x, P x → P (a • x)) (x : modeSpace) : P x := by
  obtain ⟨v,hv⟩ := x
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨p,A,r,hp,h,rfl⟩ := hv
    exact step hp h r
  | zero => exact zero
  | add x y hx hy h k => exact add ⟨x,hx⟩ ⟨y,hy⟩ h k
  | smul a x hx h => exact smul a ⟨x,hx⟩ h

private theorem avg_sq_pos {f : R} (hf : f ≠ 0) : 0 < avg (f*f) := by
  obtain ⟨x,hx⟩ : ∃ x, eval x f ≠ 0 := by
    by_contra! h
    exact hf (eval_ext (fun x => by rw [h,map_zero]))
  exact avg_pos_of_point (f*f) (fun y => by rw [map_mul]; exact mul_self_nonneg _)
    x (by rw [map_mul]; exact mul_self_pos.mpr hx)

theorem fields_positive {v : Fields J} (hv : v ≠ 0) : 0 < pairing v v := by
  rw [pairing_def]
  refine Finset.sum_pos' (fun j _ => ?_) ?_
  · by_cases h : v j = 0
    · rw [h,zero_mul,map_zero]
    exact (avg_sq_pos h).le
  obtain ⟨j,h⟩ := Function.ne_iff.mp hv
  exact ⟨j,Finset.mem_univ _,avg_sq_pos h⟩

theorem mode_positive {v : modeSpace} (hv : v ≠ 0) : 0 < pairing v.val v.val :=
  fields_positive (fun e => hv (Subtype.ext e))

theorem fields_symm (v w : Fields J) : pairing v w = pairing w v := by
  rw [pairing_def,pairing_def]
  exact Finset.sum_congr rfl (fun j _ => by rw [mul_comm])

theorem frequency_neg (p : Lattice) : freq (-p) = freq p := by
  simp [freq,freqSq]

theorem mode_ext {x y : modeSpace}
    (h : ∀ {p A}, p ≠ 0 → TT p A → ∀ r, pairing (mode p A r) x.val =
        pairing (mode p A r) y.val) : x = y := by
  have e (v : modeSpace) : pairing v.val x.val = pairing v.val y.val := by
    induction v using mode_induction with
    | step hp ha r => exact h hp ha r
    | zero => simp
    | add v w hv hw => simp only [Submodule.coe_add,map_add,LinearMap.add_apply,hv,hw]
    | smul a v hv => simp only [Submodule.coe_smul_of_tower,map_smul,LinearMap.smul_apply,hv]
  by_contra hn
  have u := mode_positive (sub_ne_zero.mpr hn)
  conv_rhs at u => arg 2; rw [Submodule.coe_sub]
  rw [map_sub,e (x-y),sub_self] at u
  exact (lt_irrefl 0) u

#print axioms mode_induction
#print axioms fields_positive
#print axioms mode_ext
end ADM.Quantum.LatticeTT
