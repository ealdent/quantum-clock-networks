import GowdySingleGrowth

/-! # Exact differential of the standing-momentum launch in both endpoints -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


abbrev Pair := ℝ × ℝ

def areas (z : Point) : Pair := (z.1.val,z.2.val)

theorem areas_cont : Continuous areas :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

def Positive (x : Pair) : Prop := 0 < x.1 ∧ 0 < x.2

theorem areas_pos (z : Point) : Positive (areas z) := ⟨z.1.property,z.2.property⟩

theorem positive_near {x : Pair} (hx : Positive x) : ∀ᶠ u in 𝓝 x, Positive u :=
  (continuous_fst.continuousAt.eventually (lt_mem_nhds hx.1)).and
    (continuous_snd.continuousAt.eventually (lt_mem_nhds hx.2))

def F (i : ℕ) (t : ℝ) : Step := scaled (freq i) 1 t

/-- Fundamental matrix at t times its inverse at s. This formula uses
solutions with fixed initial data, so derivatives in s are available too. -/
def trans (i : ℕ) (x : Pair) : Step :=
  let U := F i x.1
  let V := F i x.2
  ⟨V.a * U.d - V.b * U.c, V.b * U.a - V.a * U.b,
   V.c * U.d - V.d * U.c, V.d * U.a - V.c * U.b⟩

theorem trans_eq (i : ℕ) {x : Pair} (hx : Positive x) :
    trans i x = scaled (freq i) x.1 x.2 := by
  have h := freq_pos i
  have ha := scaled_action h zero_lt_one hx.2 (launch (freq i) x.1 1 0)
  have hb := scaled_action h zero_lt_one hx.2 (launch (freq i) x.1 0 1)
  have hr := scaled_reverse h zero_lt_one hx.1
  have hh := congrArg (fun M => (M.a,M.b,M.c,M.d)) hr
  simp only [scaled,Step.adj,Prod.mk.injEq] at hh
  simp only [Step.top,Step.bot,scaled,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2] at ha hb
  simp only [trans,F,scaled]
  rw [ha.1,hb.1,ha.2,hb.2]
  congr 1 <;> ring

@[simp] theorem trans_areas (i : ℕ) (z : Point) :
    trans i (areas z) = Fock.transfer z.1 z.2 i := trans_eq i (areas_pos z)

theorem trans_cont (i : ℕ) {x : Pair} (hx : Positive x) :
    ContinuousAt (fun u => (trans i u).a) x ∧
    ContinuousAt (fun u => (trans i u).b) x ∧
    ContinuousAt (fun u => (trans i u).c) x ∧
    ContinuousAt (fun u => (trans i u).d) x := by
  have ha (p q : ℝ) := (y_deriv (launch (freq i) 1 p q) hx.1).continuousAt.comp
    (continuous_fst.continuousAt (x := x))
  have hb (p q : ℝ) := (y_deriv (launch (freq i) 1 p q) hx.2).continuousAt.comp
    (continuous_snd.continuousAt (x := x))
  have hc (p q : ℝ) := (v_deriv (launch (freq i) 1 p q) (freq_pos i) hx.1).continuousAt.comp
    (continuous_fst.continuousAt (x := x))
  have hd (p q : ℝ) := (v_deriv (launch (freq i) 1 p q) (freq_pos i) hx.2).continuousAt.comp
    (continuous_snd.continuousAt (x := x))
  exact ⟨((hb 1 0).mul (hc 0 1)).sub ((hb 0 1).mul (hc 1 0)),
    ((hb 0 1).mul (ha 1 0)).sub ((hb 1 0).mul (ha 0 1)),
    ((hd 1 0).mul (hc 0 1)).sub ((hd 0 1).mul (hc 1 0)),
    ((hd 0 1).mul (ha 1 0)).sub ((hd 1 0).mul (ha 0 1))⟩

def line (x w : Pair) (r : ℝ) : Pair := x + r • (w - x)

theorem column_deriv (i : ℕ) (x w : Pair) (r : ℝ) (h : Positive (line x w r)) :
    let k := freq i
    let M := trans i (line x w r)
    HasDerivAt (fun t => (trans i (line x w t)).b)
      (k * (M.d * (w.2-x.2) - M.a * (w.1-x.1))) r ∧
    HasDerivAt (fun t => (trans i (line x w t)).d)
      (k * (-(1 + excess k (line x w r).2) * M.b * (w.2-x.2) - M.c * (w.1-x.1))) r := by
  have hf : HasDerivAt (fun t => (line x w t).1) (w.1-x.1) r := by
    simpa [line] using (((hasDerivAt_id' r).mul_const (w.1-x.1)).const_add x.1)
  have hg : HasDerivAt (fun t => (line x w t).2) (w.2-x.2) r := by
    simpa [line] using (((hasDerivAt_id' r).mul_const (w.2-x.2)).const_add x.2)
  have hk := freq_pos i
  have ha (p q : ℝ) := (y_deriv_k (launch (freq i) 1 p q) hk h.1).comp r hf
  have hb (p q : ℝ) := (y_deriv_k (launch (freq i) 1 p q) hk h.2).comp r hg
  have hd (p q : ℝ) := (v_deriv (launch (freq i) 1 p q) hk h.2).comp r hg
  constructor
  · convert ((hb 0 1).mul (ha 1 0)).sub ((hb 1 0).mul (ha 0 1)) using 1
    simp only [trans,F,scaled,Function.comp_apply]
    ring
  · convert ((hd 0 1).mul (ha 1 0)).sub ((hd 1 0).mul (ha 0 1)) using 1
    simp only [trans,F,scaled,Function.comp_apply,excess]
    have ht := h.2
    field_simp
    ring

#print axioms trans_eq
#print axioms column_deriv

end ADM.Gowdy.Single
