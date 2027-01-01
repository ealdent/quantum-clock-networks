import ModularTime.AreaWindowDual

/-! Each side of a clock mark is parametrized from its outside
endpoint. A Profile gives the integrated norm, the integrated
kinetic energy and the point value squared of a continuous path. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory
set_option maxHeartbeats 1600000
variable {x b L e t : ℝ}

structure Profile (x : ℝ) where
  p : ℝ
  m : ℝ
  k : ℝ
  realized : ∃ F f G g : ℝ → ℝ, Arc x F f ∧ Arc (1-x) G g ∧ F x = G (1-x) ∧
    p = F x ^ 2 ∧ m = mass x F + mass (1-x) G ∧ k = mass x f + mass (1-x) g

theorem Profile.pos (r : Profile x) : 0 ≤ r.p ∧ 0 ≤ r.m ∧ 0 ≤ r.k := by
  obtain ⟨F,f,G,g,_,_,_,h1,h2,h3⟩ := r.realized
  have h (t : ℝ) (u : ℝ → ℝ) : 0 ≤ mass t u := integral_nonneg (fun _ => sq_nonneg _)
  rw [h1,h2,h3]
  exact ⟨sq_nonneg _,add_nonneg (h _ _) (h _ _),add_nonneg (h _ _) (h _ _)⟩

theorem Profile.bound (r : Profile x) (hx : left x) (hb : b < node x) :
    price x b*r.p ≤ r.k-b*r.m := by
  obtain ⟨F,f,G,g,hF,hG,he,h1,h2,h3⟩ := r.realized
  have h := hF.edge_bound hx.1 (hb.trans (node_bounds hx).2.2)
  have j := hG.edge_bound (by linarith only [hx.2]) (show b < first (1-x) from hb)
  rw [← he] at j
  unfold cost at h j
  rw [h1,h2,h3,price]
  linarith only [h,j]

theorem mass_scale (T : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    mass T (fun x => f x/r) = mass T f/r^2 := by
  unfold mass
  simp_rw [div_pow]
  rw [integral_div]

/-- The realizing functions are included in the witness, with their
values at the common mark equal, not merely equal in absolute value. -/
theorem attain (hx : left x) (hb : b < node x) {v : ℝ} (hv : 0 < v) :
    ∃ a : Profile x, a.p = v ∧ a.m = v * lengthSq x b ∧ a.k-b*a.m = v*price x b := by
  have h1 := hx.1
  have h2 : 0 < 1-x := by linarith only [hx.2]
  have hb' := hb.trans (node_bounds hx).2.2
  let r := (√v)⁻¹
  have hz : 1/r^2 = v := by
    unfold r
    rw [inv_pow,one_div,inv_inv,Real.sq_sqrt hv.le]
  have he (T : ℝ) (f : ℝ → ℝ) : mass T (fun z => f z/r) = v*mass T f := by
    rw [mass_scale,← hz]
    ring
  let k := v*(mass x (rate b x)+mass (1-x) (rate b (1-x)))
  have hr : ∃ F f G g : ℝ → ℝ, Arc x F f ∧ Arc (1-x) G g ∧ F x = G (1-x) ∧
      v = F x ^ 2 ∧ v*lengthSq x b = mass x F + mass (1-x) G ∧
      k = mass x f + mass (1-x) g := by
    refine ⟨_,_,_,_,((normalized b x).scale r).arc x,
      ((normalized b (1-x)).scale r).arc (1-x),?_,?_,?_,?_⟩
    · rw [at_end h1 hb',at_end h2 hb]
    · rw [at_end h1 hb',div_pow,one_pow,hz]
    · rw [he,he,lengthSq,mul_add]
    · rw [he,he]
      unfold k
      ring
  refine ⟨⟨v,v*lengthSq x b,k,hr⟩,rfl,rfl,?_⟩
  have h := optimal h1 hb'
  have j := optimal h2 hb
  unfold cost at h j
  change k-b*(v*lengthSq x b) = v*price x b
  rw [price,← h,← j,lengthSq]
  unfold k
  ring

/-- The field branch B has at most e of the integrated mass and the
normalized sum of kinetic energies is at most L. -/
structure Allowed (L e : ℝ) (A B : Profile x) : Prop where
  present : 0 < A.p+B.p
  norm : 0 < A.m+B.m
  excitation : B.m ≤ e*(A.m+B.m)
  motion : A.k+B.k ≤ L*(A.m+B.m)

def share (A B : Profile x) := B.p/(A.p+B.p)

theorem upper (h : Regime x L e) (ht : t ∈ Ioo (low L e) (high x L e))
    {A B : Profile x} (ha : Allowed L e A B) :
    share A B ≤ 1/(1+odds x L e t) := by
  obtain ⟨hα,hβ⟩ := h.middle ht
  have h1 := A.bound h.loc hα.2
  have h2 := B.bound h.loc (hβ.trans (node_bounds h.loc).1)
  have h3 := mul_le_mul_of_nonneg_left ha.excitation (h.room.1.trans ht.1).le
  have h4 : price x (above L e t)*A.p + price x (below L e t)*B.p ≤ 0 := by
    unfold above below at *
    linarith only [h1,h2,ha.motion,h3]
  have hz := h.positive ht
  rw [share,div_le_div_iff₀ ha.present (by positivity),h.formula ht,one_mul,mul_add,mul_one]
  have hn := neg_pos.mpr (price_neg h.loc hα)
  rw [← mul_div_assoc,add_comm,add_le_add_iff_right,div_le_iff₀ hn]
  linarith only [h4]

end ModularTime.Gowdy.Window
