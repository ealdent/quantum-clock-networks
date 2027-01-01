import GowdySingleColumn

/-! # Local separation at any off-diagonal pair by two frequencies -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Set

/-- Measured projections of the momentum column. The two arguments are
coefficients of d and b in that order. -/
def readout (M : Step) (r : Pair) : ℝ := r.1 * M.d + r.2 * M.b

def axes : Finset Pair := {(1,0),(0,1),(1,1)}

def Same (i : ℕ) (x w : Pair) : Prop :=
  ∀ r ∈ axes, readout (trans i x) r ^ 2 = readout (trans i w) r ^ 2

private theorem gram {i : ℕ} {x w : Pair} (h : Same i x w) :
    (trans i x).b ^ 2 = (trans i w).b ^ 2 ∧
    (trans i x).d ^ 2 = (trans i w).d ^ 2 ∧
    (trans i x).b * (trans i x).d = (trans i w).b * (trans i w).d := by
  have hb := h (0,1) (by simp [axes])
  have hd := h (1,0) (by simp [axes])
  have hbd := h (1,1) (by simp [axes])
  simp only [readout,zero_mul,one_mul,add_zero,zero_add] at hb hd hbd
  exact ⟨hb,hd,by linarith only [hb,hd,hbd]⟩

theorem readout_sq {i : ℕ} {x w : Pair} (h : Same i x w) (r : Pair) :
    readout (trans i x) r ^ 2 = readout (trans i w) r ^ 2 := by
  obtain ⟨hb,hd,hbd⟩ := gram h
  unfold readout
  linear_combination r.2^2 * hb + r.1^2 * hd + 2*r.1*r.2 * hbd

def dot (i : ℕ) (z x : Pair) :=
  (trans i z).b * (trans i x).b + (trans i z).d * (trans i x).d

def cross (i : ℕ) (z x : Pair) :=
  (trans i z).d * (trans i x).b - (trans i z).b * (trans i x).d

private theorem cross_eq {i : ℕ} {z x w : Pair} (hx : 0 < dot i z x)
    (hw : 0 < dot i z w) (h : Same i x w) :
    cross i z x = cross i z w := by
  have hd : dot i z x = dot i z w := by
    have hg := readout_sq h ((trans i z).d,(trans i z).b)
    have hh : dot i z x ^ 2 = dot i z w ^ 2 := by
      unfold readout at hg
      simpa only [dot,add_comm] using hg
    nlinarith only [hx,hw,hh]
  apply mul_left_cancel₀ hx.ne'
  conv_rhs => rw [hd]
  obtain ⟨hx,hw,hb⟩ := gram h
  unfold dot cross
  linear_combination (trans i z).b*(trans i z).d * hx - (trans i z).d*(trans i z).b * hw +
    ((trans i z).d^2-(trans i z).b^2) * hb

def U (i : ℕ) (z x : Pair) :=
  (trans i z).d * (trans i x).d +
  (trans i z).b * (1 + excess (freq i) x.2) * (trans i x).b

def V (i : ℕ) (z x : Pair) :=
  (trans i z).d * (trans i x).a - (trans i z).b * (trans i x).c

private theorem near_dot (i : ℕ) {z : Pair} (hz : Positive z) :
    ∀ᶠ x in 𝓝 z, 0 < dot i z x := by
  have hp : 0 < dot i z z := by
    have h := scaled_det (freq_pos i) hz.1 hz.2
    rw [← trans_eq i hz] at h
    unfold dot
    by_contra! hg
    have hb : (trans i z).b = 0 := by nlinarith only [hg,sq_nonneg (trans i z).d]
    have hd : (trans i z).d = 0 := by nlinarith only [hg,sq_nonneg (trans i z).b]
    simp [Step.det,hb,hd] at h
  obtain ⟨_,b,_,d⟩ := trans_cont i hz
  exact ((continuousAt_const.mul b).add (continuousAt_const.mul d)).eventually
    (lt_mem_nhds hp)

private theorem UV_near {i j : ℕ} {z : Pair} (hz : Positive z)
    (h : delay i z.1 z.2 ≠ delay j z.1 z.2) :
    ∀ᶠ p : Pair × Pair in 𝓝 (z,z), U i z p.1 * V j z p.2 - U j z p.2 * V i z p.1 ≠ 0 := by
  have he (n : ℕ) : U n z z = delay n z.1 z.2 ∧ V n z z = 1 := by
    simp only [U,V,trans_eq n hz,delay_eq]
    constructor
    · ring
    · have hd := scaled_det (freq_pos n) hz.1 hz.2
      unfold Step.det at hd
      linarith only [hd]
  have hc (n : ℕ) : ContinuousAt (U n z) z ∧ ContinuousAt (V n z) z := by
    obtain ⟨a,b,c,d⟩ := trans_cont n hz
    have ht : ContinuousAt (fun x : Pair => excess (freq n) x.2) z := by
      unfold excess
      have hs := hz.2
      have hk := freq_pos n
      exact continuousAt_const.div
        (continuousAt_const.mul (continuousAt_snd.pow 2)) (by dsimp; positivity)
    exact ⟨(continuousAt_const.mul d).add
      ((continuousAt_const.mul (continuousAt_const.add ht)).mul b),
      (continuousAt_const.mul a).sub (continuousAt_const.mul c)⟩
  have hn : U i z z * V j z z - U j z z * V i z z ≠ 0 := by
    rw [(he i).1,(he i).2,(he j).1,(he j).2,mul_one,mul_one]
    exact sub_ne_zero.mpr h
  exact ((((hc i).1.comp (continuousAt_fst (p := (z,z)))).mul
     ((hc j).2.comp continuousAt_snd)).sub
       (((hc j).1.comp continuousAt_snd).mul ((hc i).2.comp continuousAt_fst))).eventually_ne hn

private theorem rolle (i : ℕ) {z x w : Pair} {S : Set Pair} (hc : Convex ℝ S)
    (hs : ∀ u ∈ S, Positive u ∧ 0 < dot i z u) (hx : x ∈ S) (hw : w ∈ S)
    (h : Same i x w) :
    ∃ u ∈ S, U i z u * (w.2-x.2) - V i z u * (w.1-x.1) = 0 := by
  let g := fun r => cross i z (line x w r)
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, line x w r ∈ S := fun _ hr =>
    hc.add_smul_sub_mem hx hw hr
  have hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt g (freq i *
      (U i z (line x w r) * (w.2-x.2) - V i z (line x w r) * (w.1-x.1))) r := by
    intro r hr
    obtain ⟨b,d⟩ := column_deriv i x w r (hs _ (hmem r hr)).1
    convert (b.const_mul (trans i z).d).sub (d.const_mul (trans i z).b) using 1
    unfold U V
    ring
  have he : g 0 = g 1 := by
    have ho : line x w 1 = w := by unfold line; rw [one_smul,add_sub_cancel]
    have hz : line x w 0 = x := by simp [line]
    simpa only [g,ho,hz] using
      cross_eq (hs x hx).2 (hs w hw).2 h
  obtain ⟨r,hr,hr'⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) he
    (fun r hr => hd r (Ioo_subset_Icc_self hr))
  exact ⟨line x w r,hmem r (Ioo_subset_Icc_self hr),(mul_eq_zero.mp hr').resolve_left
    (freq_pos i).ne'⟩

private theorem solve_pair {a b c d : ℝ} {x w : Pair}
    (h : a*d-c*b ≠ 0) (e : a*(w.2-x.2)-b*(w.1-x.1)=0)
    (f : c*(w.2-x.2)-d*(w.1-x.1)=0) : x = w := by
  apply Prod.ext
  · apply mul_left_cancel₀ h
    linear_combination a*f-c*e
  · apply mul_left_cancel₀ h
    linear_combination b*f-d*e

attribute [local irreducible] U V dot Same trans delay

theorem local_separate {z : Pair} (hz : Positive z) (hn : z.1 ≠ z.2) :
    ∃ j, ∀ᶠ p : Pair × Pair in 𝓝 (z,z), Same 0 p.1 p.2 → Same j p.1 p.2 → p.1 = p.2 := by
  obtain ⟨j,hj⟩ := distinct_delay hz.1 hz.2 hn
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (UV_near (i := 0) (j := j) hz hj)
  have hgood := (positive_near hz).and ((near_dot 0 hz).and ((near_dot j hz).and
    ((eventually_mem_set.mpr hA).and (eventually_mem_set.mpr hB))))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hgood
  have hmem := eventually_mem_set.mpr (Metric.ball_mem_nhds z hr)
  refine ⟨j,(hmem.prodMk_nhds hmem).mono ?_⟩
  rintro ⟨x,w⟩ ⟨hx,hw⟩ h₀ h₁
  change x = w
  change x ∈ Metric.ball z r at hx
  change w ∈ Metric.ball z r at hw
  change Same 0 x w at h₀
  change Same j x w at h₁
  obtain ⟨u,hu,eu⟩ := rolle 0 (z := z) (x := x) (w := w) (convex_ball z r)
    (fun _ h => ⟨(hr' h).1,(hr' h).2.1⟩) hx hw h₀
  obtain ⟨v,hv,ev⟩ := rolle j (z := z) (x := x) (w := w) (convex_ball z r)
    (fun _ h => ⟨(hr' h).1,(hr' h).2.2.1⟩) hx hw h₁
  have hd : U 0 z u * V j z v - U j z v * V 0 z u ≠ 0 :=
    hAB (show (u,v) ∈ A ×ˢ B from ⟨(hr' hu).2.2.2.1,(hr' hv).2.2.2.2⟩)
  exact solve_pair (x := x) (w := w) (a := U 0 z u) (b := V 0 z u)
    (c := U j z v) (d := V j z v) hd eu ev

#print axioms local_separate

end ADM.Gowdy.Single
