import JetWardLimitWindow

/-! # A common patch containing two alternating slots and arbitrary others -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000

variable {ι : Type} [DecidableEq ι] [Fintype ι] {o i : ι} {q a : R}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E} {B : Form ι} {m : ℕ}

/-- Only the designated two slots must be antisymmetric. -/
def Alternating (o i : ι) (T : Net ι E) : Prop :=
  ∀ n f, T n (f ∘ Equiv.swap o i) = -T n f

omit [Fintype ι] in
theorem Alternating.gram {l : Filter ℕ} [l.NeBot] (ht : Alternating o i T)
    (hb : Gram T l B) (f : ι → R) : B (pure (f ∘ Equiv.swap o i)) = -B (pure f) := by
  apply LinearMap.ext
  intro y
  rw [LinearMap.neg_apply]
  apply tendsto_nhds_unique_of_eventuallyEq (hb _ _) (hb _ _).neg
  filter_upwards with n
  rw [linear_pure,linear_pure,ht,inner_neg_left]

namespace Ordered
def join (o i : ι) (a : R) (f : ι → R) :=
  Function.update (Function.update f o a) i (f o * f i)

omit [Fintype ι] in
theorem join_swap (ho : o ≠ i) (a : R) (f : ι → R) :
    join o i a (f ∘ Equiv.swap o i) = join o i a f := by
  funext j
  by_cases he : j = i
  · subst j
    simp [join,mul_comm]
  by_cases h : j = o
  · subst j
    simp [join,ho]
  simp [join,he,h,Equiv.swap_apply_of_ne_of_ne h he]

theorem fix_extend (ha : q*a = a) {f : R} (hf : a*f=f) : q*f=f := calc
  q*f = q*(a*f) := by rw [hf]
  _ = f := by rw [← mul_assoc,ha,hf]

end Ordered

namespace PatchWard
open Ordered

theorem balance (w : PatchWard o q B) (ho : o ≠ i)
    (hh : (slots o).layer m ≤ LinearMap.ker B)
    (ha : q*a = a) {f : ι → R} (hf : ∀ j, a*f j=f j) :
    B (pure f) = B (pure (join o i a f)) := by
  have ht : InPatch q (pure (Function.update f o a)) := by
    apply InPatch.tensor
    intro j
    by_cases he : j = o
    · rw [he,Function.update_self,ha]
    · rw [Function.update_of_ne he,fix_extend ha (hf _)]
  have hcard : 2 ≤ Fintype.card ι :=
    Fintype.one_lt_card_iff.mpr ⟨o,i,ho⟩
  have he := w.slide_all hcard hh i (f o) ht
  rw [slide_pure,slide,map_sub,sub_eq_zero,Function.update_of_ne ho.symm,
    Function.update_self,Function.update_idem,mul_comm (f o) a,hf o,
    Function.update_eq_self] at he
  exact he.symm

theorem alternating (w : PatchWard o q B) (ho : o ≠ i)
    (hh : (slots o).layer m ≤ LinearMap.ker B)
    (halt : ∀ f : ι → R, B (pure (f ∘ Equiv.swap o i)) = -B (pure f))
    (ha : q*a = a) {f : ι → R} (hf : ∀ j, a*f j=f j) : B (pure f) = 0 := by
  have e : B (pure (f ∘ Equiv.swap o i)) = B (pure f) := by
    rw [w.balance ho hh ha (f:=f ∘ Equiv.swap o i) (fun j => hf _),join_swap ho,
      ← w.balance ho hh ha hf]
  apply LinearMap.ext
  intro y
  have h := LinearMap.congr_fun (halt f) y
  rw [LinearMap.neg_apply,e] at h
  rw [LinearMap.zero_apply]
  linarith

end PatchWard

theorem group_on (ho : o ≠ i) (ht : Caps T) (hr : Lower T)
    (hc : Localizes o T) (hs : SpatialOn q T) (halt : Alternating o i T)
    (ha : q*a = a) {f : ι → R} (hf : ∀ j, a*f j=f j) :
    Fades (fun n => T n f) := by
  unfold Fades
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨B,hb⟩ := ht.gram u
  obtain ⟨m,hm⟩ := hb.moderate ht (hr.equibounded ht).growth
  have hz := (hb.patch_ward o hu ht hs).alternating ho (localized_layer (hb.collar hu ht hc) hm)
    (halt.gram hb) ha hf
  have hn := hb.norm_zero (x:=pure f) (by rw [hz]; rfl)
  simpa only [linear_pure] using hn

#print axioms group_on
end ADM.Quantum.JetWard.Regulated
