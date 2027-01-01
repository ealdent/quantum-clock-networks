import DeSitterTriadCoefficient

/-! # The two opposite balanced circular triples -/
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

namespace Triad
open Product (Word reference fill)
variable (g : Triad) (e : Catalog)

def reverse : Pattern := (g.pattern e).mapRange Prod.swap rfl

theorem reverse_at (n : ℕ) : (g.reverse e) n = (g.pattern e n).swap := rfl

theorem reverse_support : (g.reverse e).support = (g.pattern e).support := by
  ext n
  simp [Finsupp.mem_support_iff,reverse_at,Prod.ext_iff,and_comm]

theorem reverse_momentum : momentum e (g.reverse e) = 0 := by
  have hh : momentum e (g.reverse e) = -momentum e (g.pattern e) := by
    funext r
    rw [momentum,reverse_support,Pi.neg_apply,momentum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [weight,reverse_at,Prod.fst_swap,Prod.snd_swap]
    ring
  rw [hh,balanced,neg_zero]

theorem reverse_word : word (g.reverse e) = g.third e
    (Circular.state (0,1)) (Circular.state (0,1)) (Circular.state (1,0)) := by
  apply Subtype.ext
  funext n
  change Circular.state (g.reverse e n) = _
  rw [reverse_at]
  by_cases hi : n = g.i e
  · subst n
    simp [pattern_i,third,second,first,fill,g.ij e,g.il e]
  by_cases hj : n = g.j e
  · subst n
    simp [pattern_j,third,second,fill,g.jl e]
  by_cases hl : n = g.l e
  · subst n
    simp [pattern_l,third,fill]
  simp [pattern_at,active,hi,hj,hl,third,second,first,fill,reference]
  exact Circular.state_vacuum

def opposite (c t : ℝ) : fixed e :=
  onFixed e c t (ket e ⟨g.reverse e,g.reverse_momentum e⟩)

theorem opposite_val (c t : ℝ) :
    (g.opposite e c t).val = prepare e c t (vector (g.reverse e)) := rfl

theorem opposite_unit (c t : ℝ) : ‖g.opposite e c t‖ = 1 := by
  rw [opposite,LinearIsometryEquiv.norm_map]
  exact (Torus.orthonormal e).1 _

theorem distinct : g.pattern e ≠ g.reverse e := by
  intro h
  have he := DFunLike.congr_fun h (g.i e)
  rw [reverse_at,pattern_i] at he
  exact (by decide : ((1,0):ℕ × ℕ) ≠ Prod.swap (1,0)) he

theorem orthogonal (c t : ℝ) : ⟪g.excited e c t,g.opposite e c t⟫_ℂ = 0 := by
  rw [excited,opposite,LinearIsometryEquiv.inner_map_map]
  exact (Torus.orthonormal e).2 (fun h => g.distinct e (congrArg Subtype.val h))

theorem triple_coordinates (f : Modes) (x y z : Weyl.H₂) :
    let h := Position₂.h.val
    let u := fill f (g.l e) h
    let v := fill u (g.j e) h
    let w := fill v (g.i e) h
    ⟪Product.ket f,Product.ket (g.third e x y z)⟫_ℂ =
    ⟪Product.ket w,Product.ket (reference Position₂.h)⟫_ℂ *
    ⟪v.val (g.i e),x⟫_ℂ * ⟪u.val (g.j e),y⟫_ℂ * ⟪f.val (g.l e),z⟫_ℂ := by
  have hl : fill (g.second e x y) (g.l e) Position₂.h.val = g.second e x y :=
    g.second_l e x y ▸ Product.fill_self _ _
  have hj : fill (g.first e x) (g.j e) Position₂.h.val = g.first e x :=
    g.first_j e x ▸ Product.fill_self _ _
  have hi : fill (reference Position₂.h) (g.i e) Position₂.h.val = reference Position₂.h :=
    Product.fill_self _ _
  dsimp only
  rw [third,Product.inner_fill_right,hl,second,Product.inner_fill_right,hj,first,
    Product.inner_fill_right,hi]

#print axioms reverse_momentum
#print axioms opposite_unit
#print axioms orthogonal
#print axioms triple_coordinates
end Triad

end ADM.Quantum.HJ.Flow.DeSitter.Torus
