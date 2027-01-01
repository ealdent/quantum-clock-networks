import GowdySingleFinite

/-! # Short intervals, including arbitrarily small nonzero delays

In a square around any equal-area pair, the first harmonic has positive
diagonal entries. The transfer column therefore has fixed orientation.
The local squares in this file do not require a lower bound on delay.
-/
noncomputable section
namespace ADM.Gowdy.Single.Near
open MeasureTheory Weyl Physical Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 860000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Set

def a (x : Pair) := (trans 0 x).a
def b (x : Pair) := (trans 0 x).b
def c (x : Pair) := (trans 0 x).c
def d (x : Pair) := (trans 0 x).d

theorem initial {s : ℝ} (hs : 0 < s) :
    a (s,s) = 1 ∧ b (s,s) = 0 ∧ c (s,s) = 0 ∧ d (s,s) = 1 := by
  simp only [a,b,c,d,trans_eq 0 (show Positive (s,s) from ⟨hs,hs⟩),scaled,
    (launch_data (freq_pos 0) hs 1 0).1,(launch_data (freq_pos 0) hs 1 0).2,
    (launch_data (freq_pos 0) hs 0 1).1,(launch_data (freq_pos 0) hs 0 1).2,and_self]

def μ (x : Pair) := 1 + excess (freq 0) x.2

def jac (x y : Pair) := a x * μ y * b y + d x * c y

theorem jac_cont {x : Pair} (hx : Positive x) :
    ContinuousAt (fun p : Pair × Pair => jac p.1 p.2) (x,x) := by
  have ha : ContinuousAt a x := (trans_cont 0 hx).1
  have hb : ContinuousAt b x := (trans_cont 0 hx).2.1
  have hc : ContinuousAt c x := (trans_cont 0 hx).2.2.1
  have hd : ContinuousAt d x := (trans_cont 0 hx).2.2.2
  have hμ : ContinuousAt μ x := by
    have ht := hx.2
    have hk := freq_pos 0
    exact continuousAt_const.add (continuousAt_const.div
        (continuousAt_const.mul (continuousAt_snd.pow 2)) (by dsimp; positivity))
  have hf := continuousAt_fst (p:=(x,x))
  have hg := continuousAt_snd (p:=(x,x))
  exact (((ha.comp hf).mul (hμ.comp hg)).mul (hb.comp hg)).add
    ((hd.comp hf).mul (hc.comp hg))

structure Box where
  l : ℝ
  h : ℝ
  regular : ∀ x ∈ Ioo l h ×ˢ Ioo l h, Positive x ∧ 0 < a x ∧ 0 < d x

def Box.region (B : Box) : Set Pair := Ioo B.l B.h ×ˢ Ioo B.l B.h

theorem exists_box {s : ℝ} (hs : 0 < s) : ∃ B : Box, B.region ∈ 𝓝 (s,s) := by
  have hp : Positive (s,s) := ⟨hs,hs⟩
  have ha : ContinuousAt a (s,s) := (trans_cont 0 hp).1
  have hd : ContinuousAt d (s,s) := (trans_cont 0 hp).2.2.2
  have h₁ : 0 < a (s,s) := (initial hs).1.symm ▸ zero_lt_one
  have h₂ : 0 < d (s,s) := (initial hs).2.2.2.symm ▸ zero_lt_one
  have hr : ∀ᶠ x in 𝓝 (s,s), Positive x ∧ 0 < a x ∧ 0 < d x :=
    (positive_near hp).and ((ha.eventually (lt_mem_nhds h₁)).and
      (hd.eventually (lt_mem_nhds h₂)))
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hr
  have hi : Ioo (s-r) (s+r) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  refine ⟨⟨s-r,s+r,?_⟩,prod_mem_nhds hi hi⟩
  rintro ⟨u,v⟩ ⟨⟨hu₁,hu₂⟩,⟨hv₁,hv₂⟩⟩
  apply he
  simp only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt]
  dsimp at *
  constructor <;> constructor <;> linarith

private theorem mvt {f g : ℝ → ℝ} (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t) :
    ∃ t ∈ Ioo (0:ℝ) 1, f 1 - f 0 = g t := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => h x (Ioo_subset_Icc_self hx))
  exact ⟨t,ht,by simpa only [sub_zero,div_one] using e.symm⟩

theorem line_zero (x y : Pair) : line x y 0 = x := by simp [line]
theorem line_one (x y : Pair) : line x y 1 = y := by unfold line; rw [one_smul,add_sub_cancel]

theorem differences {S : Set Pair} (hc : Convex ℝ S) {x y : Pair}
    (hs : ∀ z ∈ S, Positive z) (hx : x ∈ S) (hy : y ∈ S) :
    (∃ p ∈ S, b y - b x = freq 0 * (d p * (y.2-x.2) - a p * (y.1-x.1))) ∧
    (∃ q ∈ S, d y - d x = freq 0 * (-μ q * b q * (y.2-x.2) - c q * (y.1-x.1))) := by
  have hl : ∀ t ∈ Icc (0:ℝ) 1, line x y t ∈ S :=
    fun _ ht => hc.add_smul_sub_mem hx hy ht
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := column_deriv 0 x y t (hs _ (hl t ht))
  constructor
  · obtain ⟨t,ht,he⟩ := mvt (f := fun r => b (line x y r))
      (g := fun r => freq 0 * (d (line x y r) * (y.2-x.2) - a (line x y r) * (y.1-x.1)))
      (fun t ht => (hd t ht).1)
    rw [line_zero,line_one] at he
    exact ⟨_,hl t (Ioo_subset_Icc_self ht),he⟩
  obtain ⟨t,ht,he⟩ := mvt (f := fun r => d (line x y r))
    (g := fun r => freq 0 * (-μ (line x y r) * b (line x y r) * (y.2-x.2) -
      c (line x y r) * (y.1-x.1)))
    (fun t ht => (hd t ht).2)
  rw [line_zero,line_one] at he
  exact ⟨_,hl t (Ioo_subset_Icc_self ht),he⟩

namespace Box
variable (B : Box)

theorem convex : Convex ℝ B.region := (convex_Ioo _ _).prod (convex_Ioo _ _)

theorem pos : ∀ x ∈ B.region, Positive x := fun x hx => (B.regular x hx).1

theorem rectangle {x y z : Pair} (hx : x ∈ B.region) (hy : y ∈ B.region)
    (hz : z ∈ Icc x y) : z ∈ B.region :=
  ⟨⟨hx.1.1.trans_le hz.1.1,hz.2.1.trans_lt hy.1.2⟩,
    ⟨hx.2.1.trans_le hz.1.2,hz.2.2.trans_lt hy.2.2⟩⟩

theorem b_factor {x : Pair} (hx : x ∈ B.region) :
    ∃ L : ℝ, 0 < L ∧ b x = L * (x.2-x.1) := by
  have ht : (x.1,x.1) ∈ B.region := ⟨hx.1,hx.1⟩
  obtain ⟨p,hp,e⟩ := (differences B.convex B.pos ht hx).1
  refine ⟨freq 0 * d p,mul_pos (freq_pos _) (B.regular p hp).2.2,?_⟩
  simpa only [(initial (B.pos x hx).1).2.1,sub_self,mul_zero,sub_zero,mul_assoc] using e

theorem equal_b {x y : Pair} (hx : x ∈ B.region) (hy : y ∈ B.region)
    (he : b x = b y) : ∃ L : ℝ, 0 < L ∧ y.2 - x.2 = L * (y.1-x.1) := by
  obtain ⟨p,hp,e⟩ := (differences B.convex B.pos hx hy).1
  obtain ⟨ha,hd⟩ := (B.regular p hp).2
  rw [he,sub_self,eq_comm,mul_eq_zero] at e
  have g := sub_eq_zero.mp (e.resolve_left (freq_pos _).ne')
  exact ⟨a p / d p,div_pos ha hd,by rw [div_mul_eq_mul_div,←g,mul_div_cancel_left₀ _ hd.ne']⟩

end Box
#print axioms exists_box
#print axioms differences
#print axioms Box.b_factor

end ADM.Gowdy.Single.Near
