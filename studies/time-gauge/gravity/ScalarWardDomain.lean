import ScalarWardForms

/-! # A positive common domain with two copies of each intermediate grade -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Four
open JetWard JetWard.Regulated TorusSpace Filter Electric
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 2200000

abbrev Body := R × Drift × Drift

def form (p q : Body) := avg (p.1*q.1) + avg (dot p.2.1 q.2.1) + avg (dot p.2.2 q.2.2)

theorem dot_swap (p q : Drift) : dot p q = dot q p := by
  simp only [dot,mul_comm]

theorem form_symm (p q : Body) : form p q = form q p := by
  rw [form,form,mul_comm,dot_swap p.2.1,dot_swap p.2.2]

theorem form_add (p q r : Body) : form (p+q) r = form p r + form q r := by
  simp only [form,dot,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,map_add]
  abel

theorem form_scale (p q : Body) (a : ℝ) : form (a • p) q = a * form p q := by
  simp only [form,dot,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_mul_assoc,
    ← smul_add,map_smul,smul_eq_mul]
  ring

open DensityCov.Half (Test write)
theorem avg_nonneg (f : R) : 0 ≤ avg (f*f) :=
  real_inner_self_nonneg (x:=write f)

theorem dot_pos (p : Drift) : 0 ≤ avg (dot p p) := by
  simp only [dot,map_add]
  exact add_nonneg (add_nonneg (avg_nonneg _) (avg_nonneg _)) (avg_nonneg _)

theorem dot_definite (p : Drift) (h : avg (dot p p) = 0) : p = 0 := by
  simp only [dot,map_add] at h
  have u := avg_nonneg (p 0)
  have v := avg_nonneg (p 1)
  have w := avg_nonneg (p 2)
  have a := avg_square (p 0) (by linarith)
  have b := avg_square (p 1) (by linarith)
  have c := avg_square (p 2) (by linarith)
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c

theorem form_pos (p : Body) : 0 ≤ form p p :=
  add_nonneg (add_nonneg (avg_nonneg _) (dot_pos _)) (dot_pos _)

theorem form_definite (p : Body) (h : form p p = 0) : p=0 := by
  have u := avg_nonneg p.1
  have v := dot_pos p.2.1
  have w := dot_pos p.2.2
  unfold form at h
  exact Prod.ext (avg_square _ (by linarith only [u,v,w,h]))
    (Prod.ext (dot_definite _ (by linarith only [u,v,w,h]))
      (dot_definite _ (by linarith only [u,v,w,h])))

abbrev Raw := ℝ × Body × Body × ℝ
def V := Raw
instance vAdd : AddCommGroup V := inferInstanceAs (AddCommGroup Raw)
instance vModule : Module ℝ V := inferInstanceAs (Module ℝ Raw)
def parts : V ≃ₗ[ℝ] Raw := LinearEquiv.refl ℝ Raw
def mk (a : ℝ) (p q : Body) (b : ℝ) : V := (a,p,q,b)
def metric (x y : V) : ℝ :=
  (parts x).1*(parts y).1 + form (parts x).2.1 (parts y).2.1 +
    form (parts x).2.2.1 (parts y).2.2.1 + (parts x).2.2.2*(parts y).2.2.2

private def core : InnerProductSpace.Core ℝ V where
  inner := metric
  conj_inner_symm x y := by
    rw [metric,metric]
    simp only [starRingEnd_apply,star_trivial]
    rw [form_symm,form_symm (parts y).2.2.1]
    ring
  re_inner_nonneg x := by
    change 0 ≤ metric x x
    exact add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg _) (form_pos _))
      (form_pos _)) (mul_self_nonneg _)
  add_left x y z := by
    simp only [metric,map_add,Prod.fst_add,Prod.snd_add,form_add,add_mul]
    ring
  smul_left x y r := by
    change metric (r • x) y = _
    simp only [metric,map_smul,Prod.smul_fst,Prod.smul_snd,form_scale,
      smul_eq_mul,starRingEnd_apply,star_trivial]
    ring
  definite x h := by
    change metric x x = 0 at h
    change (parts x).1*(parts x).1 + form (parts x).2.1 (parts x).2.1 +
      form (parts x).2.2.1 (parts x).2.2.1 + (parts x).2.2.2*(parts x).2.2.2 = 0 at h
    have a := mul_self_nonneg (parts x).1
    have p := form_pos (parts x).2.1
    have q := form_pos (parts x).2.2.1
    have b := mul_self_nonneg (parts x).2.2.2
    apply parts.injective
    rw [map_zero]
    refine Prod.ext ?_ (Prod.ext (form_definite _ ?_) (Prod.ext (form_definite _ ?_) ?_))
    · exact mul_self_eq_zero.mp (by linarith only [h,a,p,q,b])
    · linarith only [h,a,p,q,b]
    · linarith only [h,a,p,q,b]
    · exact mul_self_eq_zero.mp (by linarith only [h,a,p,q,b])

instance vNorm : NormedAddCommGroup V :=
  letI := core
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
instance vInner : InnerProductSpace ℝ V := InnerProductSpace.ofCore core
theorem inner_eq (x y : V) : ⟪x,y⟫_ℝ = metric x y := rfl
@[simp] theorem parts_mk (a : ℝ) (p q : Body) (b : ℝ) : parts (mk a p q b) = (a,p,q,b) := rfl

#print axioms vInner
end ADM.Quantum.ScalarWard.Four
