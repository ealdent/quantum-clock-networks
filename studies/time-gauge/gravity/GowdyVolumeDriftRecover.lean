import GowdyVolumeDriftUniform
import GowdyVolumeDriftFinite

/-! # Identifying a drift without an a priori bound

Tightness traps more than half the initial mass inside a common interval.
A finite collection of threshold measurements then determines the drift
to prescribed accuracy, simultaneously for all reciprocal-phase parameters.
-/
noncomputable section
namespace ADM.Gowdy.VolumeDrift
open History Filter MeasureTheory Set VolumeFlow VolumePack VolumeTight
open ArealFourier (fourier)
open ArealFree (W)
open Weyl (phase)
open VolumeSubtract (mass run)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {X : ∀ i, Kin (E i)} {s t : ι → ℝ} {d ε : ℝ}


theorem thresholds (hs : Tendsto s u atTop) (hx : ∀ᶠ i in u, OnInterval (s i) (X i))
    (hn : ∀ᶠ i in u, ‖X i‖ = 1) (ht : TightPosition u X) (d : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset ℝ) (η : ℝ), 0 < η ∧ ∀ᶠ i in u, ∀ t : ℝ,
      (∀ c ∈ S, |mass c (run t (X i)) - mass (c-d) (X i)| < η) →
        |t / s i ^ 2 - d| < ε := by
  classical
  obtain ⟨l,hl⟩ := ht.1 (1/4) (by norm_num)
  obtain ⟨r,hr⟩ := ht.2 (1/4) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt ((r-l)/ε)
  have hrN : r ≤ l + (N:ℝ)*ε := by linarith only [(div_lt_iff₀ hε).mp hN]
  let η := 1 / (4*((N:ℝ)+1))
  have hη : 0 < η := by unfold η; positivity
  have hηN : (N:ℝ)*(2*η) < 1/2 := by
    unfold η
    field_simp
    linarith
  let S := (Finset.range (N+1)).image (fun j : ℕ => l+j*ε+d)
  refine ⟨S,η,hη,?_⟩
  have hp := ((tendsto_const_nhds (x := 2*|d+ε|)).div_atTop hs).eventually_lt_const hη
  have hm := ((tendsto_const_nhds (x := 2*|d-ε|)).div_atTop hs).eventually_lt_const hη
  filter_upwards [hs.eventually (eventually_gt_atTop 0),hx,hn,hl,hr,hp,hm]
    with i hi hiX hin hil hir hip him t h
  change mass l (X i) < 1/4 at hil
  have hpart := VolumeTight.partition (X i) r
  rw [hin,one_pow] at hpart
  have hgap : mass l (X i) + (N:ℝ)*(2*η) < mass (l+N*ε) (X i) := by
    linarith only [hil,hir,hpart,hηN,mass_mono (X i) hrN]
  refine finite_test hi hiX hin.le hip him hgap ?_
  intro j hj
  have he := h (l+j*ε+d) (Finset.mem_image.mpr
    ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩)
  rw [add_sub_cancel_right] at he
  exact he

theorem recover (hs : Tendsto s u atTop) (hx : ∀ᶠ i in u, OnInterval (s i) (X i))
    (hn : ∀ᶠ i in u, ‖X i‖ = 1) (ht : TightPosition u X)
    (hp : ∀ c : ℝ, Tendsto (fun i => mass c (run (t i) (X i)) - mass (c-d) (X i)) u (𝓝 0)) :
    Tendsto (fun i => t i / s i ^ 2) u (𝓝 d) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S,η,hη,he⟩ := thresholds hs hx hn ht d hε
  have hS : ∀ᶠ i in u, ∀ c ∈ S, |mass c (run (t i) (X i)) - mass (c-d) (X i)| < η := by
    refine (eventually_all_finset S).mpr ?_
    intro c _
    simpa only [abs_zero] using (hp c).abs.eventually_lt_const (by simpa only [abs_zero] using hη)
  filter_upwards [he,hS] with i hi hiS
  rw [Real.dist_eq]
  exact hi (t i) hiS

theorem drift_iff (hs : Tendsto s u atTop) (hx : ∀ᶠ i in u, OnInterval (s i) (X i))
    (hn : ∀ᶠ i in u, ‖X i‖ = 1) (ht : TightPosition u X) :
    (∀ c : ℝ, Tendsto (fun i => mass c (run (t i) (X i)) - mass (c-d) (X i)) u (𝓝 0)) ↔
      Tendsto (fun i => t i / s i ^ 2) u (𝓝 d) :=
  ⟨recover hs hx hn ht,pointwise hs hx (hn.mono fun _ h => h.le)⟩

theorem zero_iff (hs : Tendsto s u atTop) (hx : ∀ᶠ i in u, OnInterval (s i) (X i))
    (hn : ∀ᶠ i in u, ‖X i‖ = 1) (ht : TightPosition u X) :
    (∀ c : ℝ, Tendsto (fun i => mass c (run (t i) (X i)) - mass c (X i)) u (𝓝 0)) ↔
      Tendsto (fun i => t i / s i ^ 2) u (𝓝 0) := by
  simpa only [sub_zero] using drift_iff (t := t) (d := 0) hs hx hn ht


#print axioms thresholds
#print axioms recover
#print axioms drift_iff
#print axioms zero_iff
end ADM.Gowdy.VolumeDrift
