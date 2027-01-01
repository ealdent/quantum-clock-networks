import SliceBandwidthRatio

/-! # The shear clock realizes the joint accuracy and bracket budget -/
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
/-- A protocol can use different binary tests for each pair of candidate
times. Uniform closure is required on the whole chosen band. -/
def Feasible (A : Space → Space) (l : Filter ι) (T : ℝ) (B d e : ι → ℝ) : Prop :=
  ∃ w : ι → ℝ, Vanishes A l B w ∧ ∀ᶠ i in l, 0 ≤ w i ∧
    ∃ x : Space, ‖x‖ = 1 ∧ Supported (Icc (B i) (B i+w i)) (fourier (embed x)) ∧
      Event.Pairs Hardy.flow x T (d i) (e i)

/-- A stronger implementation with one finite shear detector and one
band-limited ray for all unknown times at a given resolution. -/
def Built (A : Space → Space) (l : Filter ι) (B d e : ι → ℝ) : Prop :=
  let W := fun i => 4*Real.log (4/e i)/d i
  Vanishes A l B W ∧ ∀ᶠ i in l, 0 ≤ W i ∧
    ∃ (g : Mesh.Grid T (d i/2)) (x : ↥(GroupLaw.domain Hardy.flow)),
      g.n = ⌊4*T/d i⌋₊ + 1 ∧ ‖x.val‖ = 1 ∧
      (⟪x.val,energy Hardy.flow x⟫_ℂ).re = B i + 2*Real.log (4/e i)/d i ∧
      (∀ t, Supported (Icc (B i) (B i+W i)) (fourier (embed (Hardy.flow t x.val)))) ∧
      Reads Hardy.flow (Confidence.meter q g) x.val T (d i) (e i)

theorem Built.feasible (h : Built q A l B d e) : Feasible A l T B d e := by
  obtain ⟨hv,hh⟩ := h
  refine ⟨_,hv,?_⟩
  filter_upwards [hh] with i hi
  obtain ⟨hw,g,x,_,hx,_,hs,hr⟩ := hi
  have hs' := hs 0
  rw [Hardy.group.zero,ContinuousLinearMap.one_apply] at hs'
  exact ⟨hw,x.val,hx,hs',((Event.discrete_reads _).mpr hr).pairs Hardy.group hx⟩

theorem build (ha : Detects A (unsharp tag tag_measurable false))
    (hb : ∀ᶠ i in l, 0 < B i)
    (hd : ∀ᶠ i in l, 0 < d i ∧ d i ≤ T/2)
    (he : ∀ᶠ i in l, 0 < e i ∧ e i ≤ 1)
    (ht : Tendsto (fun i => Real.log (4/e i)/(d i*B i)) l (𝓝 0)) :
    Built q A l B d e := by
  obtain ⟨k,hk,hk'⟩ := half_factor ha
  let W := fun i => 4*Real.log (4/e i)/d i
  have hw : ∀ᶠ i in l, 0 ≤ W i := by
    filter_upwards [hd,he] with i hi hj
    exact div_nonneg (mul_nonneg (by norm_num)
      (Real.log_nonneg ((le_div_iff₀ hj.1).mpr (by linarith [hj.2])))) hi.1.le
  refine ⟨(windows hb hw hk hk').mpr ?_,?_⟩
  · have hh := ht.const_mul 4
    rw [mul_zero] at hh
    exact hh.congr fun i => by dsimp [W]; ring
  · filter_upwards [hw,hd,he,hb] with i hi hdi hei hbi
    let g := Mesh.uniform q.duration (half_pos hdi.1)
    obtain ⟨x,hx,hE,_,hs,hr⟩ := prepare q g hdi.1 hdi.2 hbi hei.1 hei.2
    exact ⟨hi,g,x,by rw [show g = Mesh.uniform q.duration (half_pos hdi.1) from rfl,
      Mesh.uniform_size,show 2*T/(d i/2) = 4*T/d i by ring],hx,hE,hs,hr⟩
#print axioms Built.feasible
#print axioms build

end Bandwidth

end ADM.Slice
