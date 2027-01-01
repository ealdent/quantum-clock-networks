import GowdyVolumeUVTripleRegBase

/-! # Three equal detector readings within a dense, momentum-stable domain -/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open MeasureTheory History
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

open ArealWindow (event event_ae)
open ArealFourier (tensor tensor_ae)

private theorem dense_turn {s B A C c : ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (D : Submodule ℂ State) (hd : Dense (D : Set State))
    (he : ∀ x ∈ D, event (E := Radiation) hS x ∈ D)
    (x : State) (hx : ‖x‖ = 1) (hs : ∀ᵐ k : ℝ, k ∉ S → x k = 0)
    (ht : Turns (reading s A c x) B A C) :
    ∃ y ∈ D, ‖y‖ = 1 ∧ (∀ᵐ k : ℝ, k ∉ S → y k = 0) ∧
      Turns (reading s A c y) B A C ∧ Triple (reading s A c y) B A C := by
  let P := event (E := Radiation) hS
  have hf : P x = x := by
    apply Lp.ext
    filter_upwards [event_ae hS x,hs] with k hk h₁
    rw [hk]
    by_cases hmem : k ∈ S
    · exact indicator_of_mem hmem _
    · rw [indicator_of_notMem hmem,h₁ hmem]
  obtain ⟨q,hq,hlim⟩ := mem_closure_iff_seq_limit.mp (hd x)
  let u (n : ℕ) := P (q n)
  have hu : Tendsto u atTop (𝓝 x) := by
    have h := (P.continuous.tendsto x).comp hlim
    rw [hf] at h
    exact h
  let y (n : ℕ) : State := (‖u n‖ : ℂ)⁻¹ • u n
  have hn : Tendsto (fun n => (‖u n‖ : ℂ)) atTop (𝓝 1) := by
    simpa only [hx,Complex.ofReal_one] using hu.norm.ofReal
  have hy : Tendsto y atTop (𝓝 x) := by
    simpa only [inv_one,one_smul] using (hn.inv₀ one_ne_zero).smul hu
  have hh := ht.eventually (q := fun n => reading s A c (y n))
    (reading_tendsto hy s A c)
  obtain ⟨n,hyn,hne⟩ := (hh.and (hn.eventually_ne one_ne_zero)).exists
  refine ⟨y n,D.smul_mem _ (he _ (hq n)),?_,?_,hyn,hyn.triple (reading_continuous s A c _)⟩
  · have hp : ‖u n‖ ≠ 0 := fun hz => hne (by rw [hz,Complex.ofReal_zero])
    rw [show y n = (‖u n‖ : ℂ)⁻¹ • u n from rfl,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hp]
  · have hu' : ∀ᵐ k : ℝ, k ∉ S → u n k = 0 := by
      filter_upwards [event_ae hS (q n)] with k hk
      intro hmem
      exact hk.trans (indicator_of_notMem hmem _)
    filter_upwards [hu',Lp.coeFn_smul ((‖u n‖ : ℂ)⁻¹) (u n)] with k hk hz
    intro hmem
    unfold y
    rw [hz,Pi.smul_apply,hk hmem,smul_zero]

/-- Every dense complex subspace stable under the chosen band projection
contains a unit vector in that band with two strict turns and three equal readings. -/
theorem triple_of_dense {B A C l u : ℝ} (hlu : l < u) (hl : B < A) (hr : A < C)
    (s c : ℝ) (D : Submodule ℂ State) (hd : Dense (D : Set State))
    (he : ∀ x ∈ D, event (E := Radiation) (measurableSet_Icc (a := l) (b := u)) x ∈ D) :
    ∃ x ∈ D, ‖x‖ = 1 ∧ (∀ᵐ k : ℝ, k ∉ Icc l u → x k = 0) ∧
      Turns (reading s A c x) B A C ∧ Triple (reading s A c x) B A C := by
  obtain ⟨f,_,hs,hw⟩ := triple_reading hlu c
  obtain ⟨n,hn,ht,_⟩ := (hw s hl hr).exists
  let v := excite n Ω
  let x := frame A (tensor f v)
  have hx : ‖x‖ = 1 := ((frame A).norm_map _).trans hn
  have hs' : ∀ᵐ k : ℝ, k ∉ Icc l u → x k = 0 := by
    filter_upwards [frame_ae A (tensor f v),tensor_ae f v,hs] with k hk hz hm
    intro hmem
    unfold x
    rw [hk,hz,hm hmem,zero_smul,map_zero]
  have hrec : reading s A c x = record (flow (fun t => s*t)) f A c n := by
    funext b
    exact geo_transport (fun t => s*t) A b (tensor f v) c
  exact dense_turn measurableSet_Icc D hd he x hx hs' (by rwa [hrec])

/-- The repeated reading can be attained by a state differentiable at all
times, while retaining any prescribed nontrivial compact momentum band. -/
theorem regular_triple {B A C l u : ℝ} (hlu : l < u) (hl : B < A) (hr : A < C)
    (s c : ℝ) :
    ∃ x ∈ allData s A, ‖x‖ = 1 ∧ (∀ᵐ k : ℝ, k ∉ Icc l u → x k = 0) ∧
      Turns (reading s A c x) B A C ∧ Triple (reading s A c x) B A C :=
  triple_of_dense hlu hl hr s c _ (allData_dense s A) (allData_event measurableSet_Icc)

#print axioms triple_of_dense
#print axioms regular_triple

end ADM.Gowdy.VolumeUV
