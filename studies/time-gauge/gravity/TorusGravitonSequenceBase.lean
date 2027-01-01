import TorusGravitonSampleFixed
import TorusRayEvolution

/-! # One-copy instruments and a coherent error estimate under composition -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End)
open Sample (Hilbert signal)

abbrev Motion := Hilbert ≃ₗᵢ[ℂ] Hilbert

/-- One Kraus operator per record and a comparison scalar per record.
The scalar is used only for the error analysis. -/
structure Instrument (ι : Type) [Fintype ι] where
  op : ι → End
  amp : ι → ℂ
  iso : ∀ x y : Hilbert, ∑ i, ⟪op i x,op i y⟫_ℂ = ⟪x,y⟫_ℂ
  unit : ∑ i, ‖amp i‖^2 = 1

variable {ι κ : Type} [Fintype ι] [Fintype κ] {v w x y : Hilbert} {M : End}
  {a b d δ ε t s h T : ℝ} {n : ℕ}


theorem cs {f g : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i, (f i)^2 ≤ a^2) (hg : ∑ i, (g i)^2 ≤ b^2) :
    ∑ i, f i * g i ≤ a*b := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ha hb)
  rw [mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g).trans
    (mul_le_mul hf hg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem minkowski {f g : ι → Hilbert} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i, ‖f i‖^2 ≤ a^2) (hg : ∑ i, ‖g i‖^2 ≤ b^2) :
    ∑ i, ‖f i + g i‖^2 ≤ (a+b)^2 := by
  have he := cs (f:=fun i => ‖f i‖) (g:=fun i => ‖g i‖) ha hb hf hg
  calc
    _ ≤ ∑ i, (‖f i‖^2 + 2*(‖f i‖*‖g i‖) + ‖g i‖^2) :=
      Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans_eq
        (by ring)
    _ ≤ _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]; linarith

namespace Instrument
variable (P : Instrument ι) (Q : Instrument κ)

theorem kraus : ∑ i, (P.op i).adjoint * P.op i = 1 := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.sum_apply,inner_sum,ContinuousLinearMap.one_apply]
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right,P.iso]

def prob (x : Hilbert) (i : ι) := ‖P.op i x‖^2
def ideal (i : ι) := ‖P.amp i‖^2

theorem norm_sum (x : Hilbert) : ∑ i, ‖P.op i x‖^2 = ‖x‖^2 := by
  have h := congrArg Complex.re (P.iso x x)
  rw [Complex.re_sum] at h
  simp only [← inner_self_eq_norm_sq (𝕜:=ℂ)]
  exact h

theorem prob_sum (hx : ‖x‖ = 1) : ∑ i, P.prob x i = 1 := by
  unfold prob
  rw [P.norm_sum,hx,one_pow]

def Close (x : Hilbert) (a : ℝ) : Prop :=
  ∑ i, ‖P.op i x - P.amp i • x‖^2 ≤ a^2

def after : Instrument (ι × κ) where
  op z := (Q.op z.2).comp (P.op z.1)
  amp z := P.amp z.1 * Q.amp z.2
  iso x y := by
    rw [Fintype.sum_prod_type]
    simp only [ContinuousLinearMap.comp_apply,Q.iso,P.iso]
  unit := by
    rw [Fintype.sum_prod_type]
    simp only [norm_mul,mul_pow,← Finset.mul_sum,Q.unit,mul_one,P.unit]

def pull (U : Motion) : Instrument ι where
  op i := U.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((P.op i).comp U.toLinearIsometry.toContinuousLinearMap)
  amp := P.amp
  iso x y := by
    change ∑ i, ⟪U.symm (P.op i (U x)),U.symm (P.op i (U y))⟫_ℂ = _
    simp only [LinearIsometryEquiv.inner_map_map,P.iso]
  unit := P.unit

theorem pull_apply (U : Motion) (i : ι) (x : Hilbert) :
    (P.pull U).op i x = U.symm (P.op i (U x)) := rfl

theorem close_pull (U : Motion) (h : P.Close (U x) a) : (P.pull U).Close x a := by
  have he (i : ι) : ‖(P.pull U).op i x - (P.pull U).amp i • x‖ =
      ‖P.op i (U x) - P.amp i • U x‖ := by
    rw [← U.norm_map ((P.pull U).op i x - _),map_sub,map_smul,pull_apply,
      LinearIsometryEquiv.apply_symm_apply]
    rfl
  unfold Close
  simpa only [he] using h

theorem after_close (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : P.Close x a) (hq : Q.Close x b) :
    (P.after Q).Close x (a+b) := by
  let f : ι × κ → Hilbert := fun z => Q.op z.2 (P.op z.1 x - P.amp z.1 • x)
  let g : ι × κ → Hilbert := fun z => P.amp z.1 • (Q.op z.2 x - Q.amp z.2 • x)
  have hf : ∑ z, ‖f z‖^2 ≤ a^2 := by
    rw [Fintype.sum_prod_type]
    simp only [f,Q.norm_sum]
    exact hp
  have hg : ∑ z, ‖g z‖^2 ≤ b^2 := by
    rw [Fintype.sum_prod_type]
    simp only [g,norm_smul,mul_pow,← Finset.mul_sum]
    rw [← Finset.sum_mul,P.unit,one_mul]
    exact hq
  refine le_trans ?_ (minkowski ha hb hf hg)
  apply le_of_eq
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [after,ContinuousLinearMap.comp_apply,f,g,map_sub,map_smul,smul_sub,smul_smul,
    sub_add_sub_cancel]

def relabel (e : ι ≃ κ) : Instrument κ where
  op k := P.op (e.symm k)
  amp k := P.amp (e.symm k)
  iso x y := (e.symm.sum_comp (fun i => ⟪P.op i x,P.op i y⟫_ℂ)).trans (P.iso x y)
  unit := (e.symm.sum_comp (fun i => ‖P.amp i‖^2)).trans P.unit

theorem relabel_close (e : ι ≃ κ) (hp : P.Close x a) : (P.relabel e).Close x a :=
  (e.symm.sum_comp (fun i => ‖P.op i x - P.amp i • x‖^2)).le.trans hp

#print axioms after_close
#print axioms kraus
#print axioms norm_sum
#print axioms close_pull
end Instrument

end ADM.Quantum.Osgood.Pair.Sequence
