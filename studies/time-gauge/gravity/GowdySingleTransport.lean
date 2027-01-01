import GowdySingleBudget
import GowdySingleDelay

/-! # Continuous joint dependence of the accumulated energy coefficients

A change of reference via the exact transfer gives a difference of
two fixed-reference integrals. This also handles reversed intervals.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Renorm

/-- One positive start and one positive end, also allowing equal areas. -/
def intervalCost (z : Point) := Operator.accumulated z.1.property z.1.property z.2.property

def idealGamma (S : Finset ℕ) (z : Point) := geometricCost (intervalCost z) S

theorem raw_reference {k s u : ℝ} (hk : 0 < k) (hs : 0 < s) (hu : 0 < u) (q p : ℝ) :
    (Renorm.raw k s u).eval q p =
      (Renorm.raw k 1 u).eval ((scaled k s 1).top q p) ((scaled k s 1).bot q p) := by
  have he := scaled_action hk zero_lt_one hu (UV.launch k s q p)
  obtain ⟨hy,hv⟩ := scaled_transfer hk hs hu q p
  obtain ⟨hy',hv'⟩ := scaled_transfer hk hs zero_lt_one q p
  rw [hy,hv,hy',hv'] at he
  rw [raw_eval,raw_eval,he.1,he.2]

theorem cost_reference {k s t : ℝ} (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) (q p : ℝ) :
    let u := (scaled k s 1).top q p
    let v := (scaled k s 1).bot q p
    (integrated k s s t).eval q p =
      (integrated k 1 1 t).eval u v - (integrated k 1 1 s).eval u v := by
  intro u v
  have hi {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      IntervalIntegrable (fun r => (Renorm.raw k 1 r).eval u v) volume x y := by
    obtain ⟨h₁,h₂,h₃⟩ := raw_integrable hk 1 hx hy
    exact ((h₁.mul_const (u^2)).add (((h₂.const_mul 2).mul_const u).mul_const v)).add
      (h₃.mul_const (v^2))
  rw [integrated_eval hk s hs ht,integrated_eval hk 1 zero_lt_one ht,
    integrated_eval hk 1 zero_lt_one hs,
    ←intervalIntegral.integral_add_adjacent_intervals (hi zero_lt_one hs) (hi hs ht),
    add_sub_cancel_left]
  exact intervalIntegral.integral_congr fun _ hu =>
    raw_reference hk hs ((lt_min hs ht).trans_le hu.1) q p

theorem integrated_reading (i : ℕ) (q p : ℝ) :
    Continuous (fun z : Point => ((intervalCost z).F i).eval q p) := by
  let k := freq i
  let f := fun z : Point => (z.1,Fock.origin)
  let u := fun z : Point => (Fock.transfer (f z).1 (f z).2 i).top q p
  let v := fun z : Point => (Fock.transfer (f z).1 (f z).2 i).bot q p
  have hk : 0 < k := freq_pos i
  have hf : Continuous f := continuous_fst.prodMk continuous_const
  obtain ⟨ha,hb,hc,hd⟩ := transfer_cont i
  have hu : Continuous u := ((ha.comp hf).mul continuous_const).add ((hb.comp hf).mul continuous_const)
  have hv : Continuous v := ((hc.comp hf).mul continuous_const).add ((hd.comp hf).mul continuous_const)
  have ha' {g : Point → Time} (hg : Continuous g) :
      Continuous (fun z : Point => (integrated k 1 1 (g z).val).eval (u z) (v z)) := by
    rw [continuous_iff_continuousAt]
    intro z
    have he := (continuous_subtype_val.comp hg).continuousAt (x:=z)
    obtain ⟨hx,hy,hp,_⟩ := integrated_continuous hk 1 zero_lt_one (g z).property
    exact ((((hx.comp (f:=fun u => (g u).val) (x:=z) he).mul (hu.continuousAt.pow 2)).add
      (((continuousAt_const.mul (hy.comp (f:=fun u => (g u).val) (x:=z) he)).mul hu.continuousAt).mul hv.continuousAt))).add
        ((hp.comp (f:=fun u => (g u).val) (x:=z) he).mul (hv.continuousAt.pow 2))
  exact (ha' continuous_snd |>.sub (ha' continuous_fst)).congr
    fun z => (cost_reference hk z.1.property z.2.property q p).symm

#print axioms cost_reference
#print axioms integrated_reading

end ADM.Gowdy.Single
