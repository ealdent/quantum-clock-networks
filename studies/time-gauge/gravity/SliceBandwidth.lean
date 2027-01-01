import SliceBandwidthBuild
import SliceBandwidthLower

/-! # When clock accuracy and uniform suppression of the bracket defect are compatible -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Bandwidth
open Hardy Shift GroupLaw BinaryCell Sample Confidence
open Gowdy.Weyl (fourier)
open Quantum.TorusAtlas (Atlas)
open Quantum.Motion (Launch)
variable {ι : Type*} {l : Filter ι} {A : Space → Space}
  {B d e w : ι → ℝ} {s c a T ε p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State} (q : Launch u a j p T ε γ)
theorem Feasible.necessary (hf : Feasible A l T B d e)
    (ha : Detects A (unsharp tag tag_measurable false))
    (hb : ∀ᶠ i in l, 0 < B i)
    (hd : ∀ᶠ i in l, 0 < d i ∧ 8*d i ≤ T)
    (he : ∀ᶠ i in l, 0 < e i ∧ e i ≤ 1/64) :
    Tendsto (fun i => Real.log (4/e i)/(d i*B i)) l (𝓝 0) := by
  obtain ⟨w,hv,hh⟩ := hf
  obtain ⟨k,hk,hk'⟩ := half_factor ha
  have hw : ∀ᶠ i in l, 0 ≤ w i := hh.mono fun _ h => h.1
  have hu := ((windows hb hw hk hk').mp hv).const_mul (4*Real.pi)
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hb,hd,he] with i hi hj ht
    exact div_nonneg (Real.log_nonneg ((le_div_iff₀ ht.1).mpr (by linarith [ht.2])))
      (mul_pos hj.1 hi).le
  · filter_upwards [hb,hd,he,hh] with i hi hj ht hs
    obtain ⟨hw,x,hx,hp,hr⟩ := hs
    apply compare_width ht.1 ht.2 hj.1 hj.2 hi hw
    exact width_both hx hp hj.1 (by linarith [hj.1,hj.2]) (by linarith [ht.2]) hr

theorem criterion (ha : Detects A (unsharp tag tag_measurable false))
    (hb : ∀ᶠ i in l, 0 < B i)
    (hd : ∀ᶠ i in l, 0 < d i ∧ 8*d i ≤ T)
    (he : ∀ᶠ i in l, 0 < e i ∧ e i ≤ 1/64) :
    (Feasible A l T B d e ↔ Tendsto (fun i => Real.log (4/e i)/(d i*B i)) l (𝓝 0)) ∧
    (Built q A l B d e ↔ Feasible A l T B d e) := by
  have h₁ := build (l:=l) (B:=B) (d:=d) (e:=e) q ha hb
    (hd.mono (fun i hi => ⟨hi.1,by linarith [hi.1,hi.2]⟩))
    (he.mono (fun i hi => ⟨hi.1,by linarith [hi.2]⟩))
  have h₂ := fun (hf : Feasible A l T B d e) => hf.necessary ha hb hd he
  exact ⟨⟨h₂,fun h => (h₁ h).feasible q⟩,⟨fun h => h.feasible q,fun h => h₁ (h₂ h)⟩⟩
#print axioms Feasible.necessary
#print axioms criterion

end Bandwidth

end ADM.Slice
