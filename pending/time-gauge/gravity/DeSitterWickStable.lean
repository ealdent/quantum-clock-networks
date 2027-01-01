import DeSitterWickMask

/-! # Termwise stabilization and uniform absolute control of cutoff paths -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


variable (e : Catalog) (c t : ℝ)

def Stable (F : Finset Site → ↥(fast e c t)) (x : fast e c t) : Prop :=
  ∃ (ι : Type) (u : ι → Balanced e) (a : ι → ℂ) (A : Finset Site → ι → ℂ),
    Absolute e u a ∧ presented e c t u a x.val ∧
    (∀ s, presented e c t u (A s) (F s).val) ∧
    (∀ s i, ‖A s i‖ ≤ ‖a i‖) ∧ (∀ i, ∀ᶠ s in atTop, A s i = a i)

theorem stable_const (x : fast e c t) : Stable e c t (fun _ => x) x :=
  ⟨Balanced e,id,coord e c t x.val,fun _ => coord e c t x.val,
    x.property,expansion _ _ _ _,fun _ => expansion _ _ _ _,
    fun _ _ => le_rfl,fun _ => Eventually.of_forall fun _ => rfl⟩

theorem stable_step (B : Coeffs e) (h : Rapid e B) (hh : Hermitian e B)
    {F : Finset Site → ↥(fast e c t)} {x : fast e c t} (hx : Stable e c t F x) :
    Stable e c t (fun s => finiteAction e c t B s h (F s)) (action e c t B h x) := by
  obtain ⟨ι,u,a,A,ha,hx,hF,hA,hstab⟩ := hx
  refine ⟨ι × Channel e,ends e u,nextAmp e B u a,fun s => nextAmp e (mask e B s) u (A s),
    absolute_step e B u a h ha,presented_step e c t B u a h hh ha x hx,
    fun s => presented_step e c t _ u _ (mask_rapid e B s h) (mask_hermitian e B s hh)
      (ha.le e (hA s)) (F s) (hF s),?_,?_⟩
  · intro s p
    simp only [nextAmp,mask_entry,norm_mul]
    apply mul_le_mul (hA s p.1) _ (norm_nonneg _) (norm_nonneg _)
    split <;> simp
  · intro p
    filter_upwards [hstab p.1,eventually_ge_atTop p.2.1.val.support] with s hs hg
    simp only [nextAmp,hs,mask_entry,if_pos (mem_cutoff.mpr hg)]

private theorem vanishing {ι X : Type} {L : Filter X}
    (D : ι → ℝ) (hD : Summable D) (d : X → ι → ℝ)
    (hd : ∀ s i, 0 ≤ d s i ∧ d s i ≤ D i) (hstab : ∀ i, ∀ᶠ s in L, d s i = 0) :
    Tendsto (fun s => ∑' i, d s i) L (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨S,hS⟩ := ((tendsto_tsum_compl_atTop_zero D).eventually (gt_mem_nhds hε)).exists
  have hS' : ∀ᶠ s in L, ∀ i ∈ S, d s i = 0 :=
    (eventually_all_finset S).mpr fun i _ => hstab i
  filter_upwards [hS'] with s hs
  have hm : Summable (d s) :=
    Summable.of_nonneg_of_le (fun i => (hd s i).1) (fun i => (hd s i).2) hD
  have h₁ : Summable (fun i : {j // j ∉ S} => d s i.val) := hm.subtype _
  have h₂ : Summable (fun i : {j // j ∉ S} => D i.val) := hD.subtype _
  have he := h₁.tsum_le_tsum (fun i : {j // j ∉ S} => (hd s i.val).2) h₂
  have ht : (∑' i : {j // j ∉ S}, d s i.val) < ε := he.trans_lt hS
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (tsum_nonneg (fun i => (hd s i).1)),
    ← hm.sum_add_tsum_compl (s := S),Finset.sum_eq_zero hs,zero_add]
  exact ht

private theorem limit_of_columns {ι E X : Type} [NormedAddCommGroup E] {L : Filter X}
    {x : E} {F : X → E} (D : ι → ℝ) (hD : Summable D)
    (v : ι → E) (f : X → ι → E) (hx : HasSum v x) (hF : ∀ s, HasSum (f s) (F s))
    (hd : ∀ s i, ‖f s i - v i‖ ≤ D i) (hstab : ∀ i, ∀ᶠ s in L, f s i = v i) :
    Tendsto F L (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := vanishing D hD (fun s i => ‖f s i - v i‖)
    (fun s i => ⟨norm_nonneg _,hd s i⟩)
    (fun i => (hstab i).mono fun s hs => by simp only [hs,sub_self,norm_zero])
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) h
  rw [dist_eq_norm]
  have ht : HasSum (fun i => f s i - v i) (F s - x) := (hF s).sub hx
  have hm : Summable (fun i => ‖f s i - v i‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) (hd s) hD
  exact ht.norm_le_of_bounded hm.hasSum (fun i => le_rfl)

theorem stable_limit {F : Finset Site → ↥(fast e c t)} {x : fast e c t}
    (hx : Stable e c t F x) : Tendsto (fun s => (F s).val) atTop (𝓝 x.val) := by
  obtain ⟨ι,u,a,A,ha,hx,hF,hA,hstab⟩ := hx
  refine limit_of_columns (fun i => ‖a i‖ + ‖a i‖) ((ha.norm e).add (ha.norm e))
    (fun i => a i • prepared e c t (u i)) (fun s i => A s i • prepared e c t (u i))
    hx hF ?_ ?_
  · intro s i
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_smul,(prepared_orthonormal e c t).norm_eq_one,mul_one]
    exact add_le_add (hA s i) le_rfl
  · intro i
    filter_upwards [hstab i] with s hs
    rw [hs]

#print axioms stable_step
#print axioms stable_limit
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
