import DeSitterTriad

/-! # Unique three-wave labels and both physical circular orientations -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

/-- The positive pair is unordered in the physical excitation. An external
enumeration only breaks ties, while the third ray is fixed by momentum. -/
abbrev Ordered (e : Catalog) := {g : Triad // e.symm g.a < e.symm g.b}

namespace Burst

def sumK (g : Triad) := siteK g.a + siteK g.b + siteK g.d

theorem sumK_pos (g : Triad) : 0 < sumK g :=
  add_pos (add_pos (siteK_pos _) (siteK_pos _)) (siteK_pos _)

variable (e : Catalog)

private theorem at_plus (g : Triad) (n : ℕ) (h : g.pattern e n = (1,0)) :
    n = g.i e ∨ n = g.j e := by
  rw [g.pattern_at] at h
  by_cases hn : n = g.l e
  · subst n; simp [Triad.active] at h
  by_contra! he
  simp [Triad.active,he.1,he.2,hn,Prod.ext_iff] at h

private theorem at_minus (g : Triad) (n : ℕ) (h : g.pattern e n = (0,1)) :
    n = g.l e := by
  rw [g.pattern_at] at h
  by_contra hn
  rw [if_neg hn] at h
  split at h <;> simp [Prod.ext_iff] at h

theorem ordered_ext {g h : Ordered e} (ha : g.val.a = h.val.a) (hb : g.val.b = h.val.b)
    (hd : g.val.d = h.val.d) : g = h := by
  apply Subtype.ext
  generalize g.val = x at *
  generalize h.val = y at *
  cases x
  cases y
  congr

theorem plus_injective : Function.Injective (fun g : Ordered e => g.val.pattern e) := by
  intro g h he
  change g.val.pattern e = h.val.pattern e at he
  have hi := at_plus e h.val (g.val.i e) (by rw [← he,g.val.pattern_i])
  have hj := at_plus e h.val (g.val.j e) (by rw [← he,g.val.pattern_j])
  have hl := at_minus e h.val (g.val.l e) (by rw [← he,g.val.pattern_l])
  have hg : g.val.i e < g.val.j e := g.property
  have hh : h.val.i e < h.val.j e := h.property
  exact ordered_ext e (e.symm.injective (show g.val.i e = h.val.i e by omega))
    (e.symm.injective (show g.val.j e = h.val.j e by omega)) (e.symm.injective hl)

theorem minus_injective : Function.Injective (fun g : Ordered e => g.val.reverse e) := by
  intro g h he
  apply plus_injective e
  apply Finsupp.ext
  intro n
  exact congrArg Prod.swap (DFunLike.congr_fun he n)

theorem opposite_distinct (g h : Triad) : g.pattern e ≠ h.reverse e := by
  intro he
  have hrev (n : ℕ) := congrArg Prod.swap (DFunLike.congr_fun he n)
  have hi := at_minus e h (g.i e) (by
    specialize hrev (g.i e)
    rw [g.pattern_i,h.reverse_at,Prod.swap_swap] at hrev
    exact hrev.symm)
  have hj := at_minus e h (g.j e) (by
    specialize hrev (g.j e)
    rw [g.pattern_j,h.reverse_at,Prod.swap_swap] at hrev
    exact hrev.symm)
  exact g.ij e (hi.trans hj.symm)

def address (z : Ordered e × Bool) : Balanced e :=
  if z.2 then ⟨z.1.val.reverse e,z.1.val.reverse_momentum e⟩ else z.1.val.label e

theorem address_injective : Function.Injective (address e) := by
  rintro ⟨g,w⟩ ⟨h,v⟩ he
  have hp := congrArg Subtype.val he
  cases w <;> cases v
  · rw [show g = h from plus_injective e hp]
  · exact (opposite_distinct e _ _ hp).elim
  · exact (opposite_distinct e _ _ hp.symm).elim
  · rw [show g = h from minus_injective e hp]

variable (c t : ℝ)

def mode (z : Ordered e × Bool) := onFixed e c t (ket e (address e z))

theorem orthonormal : Orthonormal ℂ (mode e c t) := by
  classical
  rw [orthonormal_iff_ite]
  intro x y
  rw [mode,mode,LinearIsometryEquiv.inner_map_map]
  exact orthonormal_iff_ite.mp ((Torus.orthonormal e).comp _ (address_injective e)) x y

theorem plus : Orthonormal ℂ (fun g : Ordered e => g.val.excited e c t) :=
  (orthonormal e c t).comp (fun g => (g,false)) (fun _ _ h => congrArg Prod.fst h)

theorem minus : Orthonormal ℂ (fun g : Ordered e => g.val.opposite e c t) :=
  (orthonormal e c t).comp (fun g => (g,true)) (fun _ _ h => congrArg Prod.fst h)

theorem disjoint (g h : Ordered e) :
    ⟪g.val.excited e c t,h.val.opposite e c t⟫_ℂ = 0 := by
  rw [Triad.excited,Triad.opposite,LinearIsometryEquiv.inner_map_map]
  apply (Torus.orthonormal e).2
  exact fun he => opposite_distinct e g.val h.val (congrArg Subtype.val he)

theorem bessel (x : fixed e) :
    Summable (fun z => ‖⟪mode e c t z,x⟫_ℂ‖^2) ∧
      (∑' z, ‖⟪mode e c t z,x⟫_ℂ‖^2) ≤ ‖x‖^2 :=
  ⟨(orthonormal e c t).inner_products_summable x,
    (orthonormal e c t).tsum_inner_products_le x⟩

#print axioms plus_injective
#print axioms opposite_distinct
#print axioms address_injective
#print axioms orthonormal
#print axioms bessel

end Burst

end ADM.Quantum.HJ.Flow.DeSitter.Torus
