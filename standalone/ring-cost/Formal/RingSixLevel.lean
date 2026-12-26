import Formal.RingSixHull

/-!
Extract an exact intermediate observation at *any* small positive level.
Two applications of the compact penalty lemma keep the order of the
limits explicit. There is no compactness assumption on a class of trees.
-/
noncomputable section
namespace RingSix
open RingGap RingLimit

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

def segmentAt (t : ℝ) (x y : Z) := (1-t) • x + t • y
omit [FiniteDimensional ℝ Z] in
theorem on_segment (a : Z →ₗ[ℝ] ℝ) (t : ℝ) (x y : Z) :
    a (segmentAt t x y) = RingCrossing.mix t (a x) (a y) := by
  simp only [segmentAt,map_add,map_smul,smul_eq_mul,RingCrossing.mix]

def tilt (g σ H : Z →ₗ[ℝ] ℝ) (a b : ℝ) := g - a • σ - b • H

structure Road (S C : Set Z) (q g σ H : Z →ₗ[ℝ] ℝ) (r η : ℝ) : Prop where
  compact : IsCompact S
  inner : IsCompact C
  comb : C ⊆ convexHull ℝ S
  nonneg : ∀ x ∈ S, 0 ≤ H x
  charge : ∀ x ∈ S, H x = 0 → 0 ≤ σ x
  ends : ∀ x ∈ S, H x = 0 → σ x = 0 → 0 < q x → g x ≤ 0
  live : 0 < η
  approach : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    ∃ (V : Type) (T : History V) (F : V → Z) (v : V), q (F v) = r ∧
    3*η < tilt g σ H a b (F v) ∧ T.Fair (fun i => tilt g σ H a b (F i)) ∧
    (∀ i, T.terminal i → F i ∈ S) ∧
    ∀ i j, T.next i j → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → segmentAt t (F i) (F j) ∈ C

variable {S C : Set Z} {q g σ H : Z →ₗ[ℝ] ℝ} {r η u : ℝ}

theorem penalize (d : IsCompact S) (h : ∀ x ∈ S, 0 ≤ H x)
    (s : ∀ x ∈ S, H x = 0 → 0 ≤ σ x)
    (n : ∀ x ∈ S, H x = 0 → σ x = 0 → g x ≤ η) (p : 0 < η) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ x ∈ S, tilt g σ H a b x ≤ 3*η := by
  have hH := H.continuous_of_finiteDimensional
  have hs := σ.continuous_of_finiteDimensional
  have hg := g.continuous_of_finiteDimensional
  have m : IsCompact {x ∈ S | H x = 0} := d.inter_right (isClosed_eq hH continuous_const)
  obtain ⟨a,pa,w⟩ := penalty m (hg.sub (continuous_const (y := η))) hs
    (fun x hx => s x hx.1 hx.2) (fun x hx dx => sub_nonpos.mpr (n x hx.1 hx.2 dx)) p
  have y (x) (hx : x ∈ S) (z : H x = 0) : g x - a * σ x - 2*η ≤ 0 := by
    have v : g x - η ≤ η + a * σ x := w x ⟨hx,z⟩
    linarith
  obtain ⟨b,pb,t⟩ := penalty d ((hg.sub (continuous_const.mul hs)).sub continuous_const)
    hH h y p
  refine ⟨a,b,pa,pb,fun x hx => ?_⟩
  have v : g x - a * σ x - 2*η ≤ η + b * H x := t x hx
  simp only [tilt,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  linarith

namespace Road
variable (a : Road S C q g σ H r η)
include a

theorem exact_level (p : 0 < u) (v : u < r) :
    ∃ x ∈ C, q x = u ∧ H x = 0 ∧ σ x = 0 ∧ η ≤ g x := by
  by_contra! n
  let D := {x ∈ S | u ≤ q x} ∪ {x ∈ C | q x = u}
  have cq := q.continuous_of_finiteDimensional
  have compact : IsCompact D := (a.compact.inter_right (isClosed_le continuous_const cq)).union
    (a.inner.inter_right (isClosed_eq cq continuous_const))
  have incl : D ⊆ convexHull ℝ S := by
    rintro x (y | y)
    · exact subset_convexHull ℝ _ y.1
    exact a.comb y.1
  have first (x) (hx : x ∈ D) := hull_nonneg H a.nonneg (incl hx)
  have second (x) (hx : x ∈ D) (z : H x = 0) : 0 ≤ σ x :=
    hull_nonneg σ (fun y hy => a.charge y hy.1 hy.2) (hull_face H a.nonneg (incl hx) z)
  have last' (x) (hx : x ∈ D) (z : H x = 0) (w : σ x = 0) : g x ≤ η := by
    rcases hx with m|m
    · exact (a.ends _ m.1 z w (p.trans_le m.2)).trans a.live.le
    exact (n x m.1 m.2 z w).le
  obtain ⟨b,c,lb,lc,stop⟩ := penalize compact first second last' a.live
  let L := tilt g σ H b c
  obtain ⟨V,T,F,o,start,d,f,e,y⟩ := a.approach b c lb lc
  have step (i j : V) (m : T.next i j) (fi : 3*η < L (F i)) (fj : 3*η < L (F j))
      (hi : u ≤ q (F i)) : u ≤ q (F j) := by
    by_contra! k
    obtain ⟨t,lt,gt,eq⟩ := RingCrossing.interpolate hi k
    have cross := y _ _ m t lt gt
    have z : L (segmentAt t (F i) (F j)) ≤ 3*η := stop _ (.inr ⟨cross,by rw [on_segment,eq]⟩)
    rw [on_segment] at z
    unfold RingCrossing.mix at z
    rcases lt_or_eq_of_le lt with t'|rfl
    · linarith only [z,mul_lt_mul_of_pos_left fj t',
        mul_le_mul_of_nonneg_left fi.le (sub_nonneg.mpr gt)]
    · simp only [sub_zero,one_mul,zero_mul,add_zero] at z
      exact fi.not_ge z
  obtain ⟨i,h,end',q'⟩ := T.trace f (P := fun i => u ≤ q (F i)) o d
    (v.le.trans_eq start.symm) step
  exact end'.not_ge (stop _ (.inl ⟨e _ h,q'⟩))

theorem ideal_level (p : 0 < u) (v : u < r) :
    ∃ x ∈ C, q x = u ∧ η ≤ g x ∧
      x ∈ convexHull ℝ {y ∈ {y ∈ S | H y = 0} | σ y = 0} := by
  obtain ⟨x,m,w,h,s,g'⟩ := a.exact_level p v
  exact ⟨x,m,w,g',hull_face σ (fun _ y => a.charge _ y.1 y.2) (hull_face H a.nonneg (a.comb m) h) s⟩

end Road
end RingSix
