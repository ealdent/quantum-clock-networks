import EinsteinLoopRadial

/-! # One bound covering all orderings of the three leg sizes -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


def triWeight (g : Triad) :=
  legWeight g.a g.b + legWeight g.a g.d + legWeight g.b g.d

theorem triWeight_nonneg (g : Triad) : 0 ≤ triWeight g :=
  add_nonneg (add_nonneg (leg_nonneg _ _) (leg_nonneg _ _)) (leg_nonneg _ _)

theorem triWeight_le (g : Triad) :
    e₁ (frequencies g) * (frequencies g).sum / (frequencies g).prod ≤
      2 * triWeight g := by
  have hx := siteK_pos g.a
  have hy := siteK_pos g.b
  have hz := siteK_pos g.d
  have he : e₁ (frequencies g) * (frequencies g).sum / (frequencies g).prod =
      triWeight g + 3 * invK g.a * invK g.b * invK g.d := by
    simp only [e₁,frequencies,Triple.sum,Triple.prod,triWeight,legWeight,invK]
    field_simp
    ring
  rw [he]
  unfold triWeight legWeight
  have u := invK_pos g.a
  have v := invK_pos g.b
  have w := invK_pos g.d
  linarith only [mul_nonneg (sq_nonneg (invK g.a - invK g.b)) w.le,
    mul_nonneg (sq_nonneg (invK g.b - invK g.d)) u.le,
    mul_nonneg (sq_nonneg (invK g.d - invK g.a)) v.le,
    mul_nonneg (mul_nonneg u.le v.le) w.le]

variable (e : Catalog)

private def keyAD (g : Ordered e) : PairKey := ((g.val.a,g.val.d),g.val.b.2)
private def keyBD (g : Ordered e) : PairKey := ((g.val.b,g.val.d),g.val.a.2)

private theorem injectiveAD : Function.Injective (keyAD e) := by
  intro g h he
  have ha : g.val.a = h.val.a := congrArg (fun z => z.1.1) he
  have hd : g.val.d = h.val.d := congrArg (fun z => z.1.2) he
  have hb : g.val.b.2 = h.val.b.2 := congrArg (fun z => z.2) he
  refine Burst.ordered_ext e ha (Prod.ext (Subtype.ext ?_) hb) hd
  apply add_left_cancel (a := g.val.a.1.val)
  rw [g.val.sum,ha,h.val.sum,hd]

private theorem injectiveBD : Function.Injective (keyBD e) := by
  intro g h he
  have hb : g.val.b = h.val.b := congrArg (fun z => z.1.1) he
  have hd : g.val.d = h.val.d := congrArg (fun z => z.1.2) he
  have ha : g.val.a.2 = h.val.a.2 := congrArg (fun z => z.2) he
  refine Burst.ordered_ext e (Prod.ext (Subtype.ext ?_) ha) hb hd
  apply add_right_cancel (b := g.val.b.1.val)
  rw [g.val.sum,hb,h.val.sum,hd]

private theorem key_bound (N : ℕ) (p : Ordered e → PairKey) (hi : Function.Injective p)
    (hs : ∀ g, (p g).1.1 ∈ g.val.support ∧ (p g).1.2 ∈ g.val.support) :
    (∑ g ∈ cutoff e (sites N), keyWeight (p g)) ≤ 4000000 * (N:ℝ)^3 := by
  classical
  rw [← Finset.sum_image hi.injOn]
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => leg_nonneg _ _)).trans
    (key_sum N)
  intro x hx
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hx
  have h := mem_cutoff.mp hg
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
    ⟨h (hs g).1,h (hs g).2⟩,Finset.mem_univ _⟩

theorem triWeight_sum (N : ℕ) :
    (∑ g ∈ cutoff e (sites N), triWeight g.val) ≤ 12000000 * (N:ℝ)^3 := by
  have ha := key_bound e N _ (Burst.key_injective e) (fun g => by simp [Burst.key,Triad.support])
  have hb := key_bound e N _ (injectiveAD e) (fun g => by simp [keyAD,Triad.support])
  have hd := key_bound e N _ (injectiveBD e) (fun g => by simp [keyBD,Triad.support])
  simp only [triWeight,Finset.sum_add_distrib]
  exact (add_le_add (add_le_add ha hb) hd).trans (by linarith)

#print axioms triWeight_le
#print axioms triWeight_sum
end ADM.Quantum.HJ.TensorCubic.Loop
