import GraphExtract
import ADMLocalLapse

/-! # The simultaneous normal graph loses every polynomial residual

A normal at any polynomial input is a finite sum of lapse-smeared
local densities multiplied by fixed polynomials. All such families of
outputs already occur as limits over zero. Shifts survive unchanged.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler MeasureTheory Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1050000

theorem gamma_multiplier (N : R) (a b : L) :
    mult (γ N a b) = mult (weighted (γ 1 a b) N) := by
  apply mult_eq
  apply (ofLabel_eq _ _).mpr
  intro z
  rw [weighted_value]
  change avg (region.read z (region.localPair (region.momenta a)
    ((kernel N).act (region.momenta b)))) =
    avg (N * region.read z (region.localPair (region.momenta a)
      ((kernel 1).act (region.momenta b))))
  have h (j : J) : region.read z ((kernel N).act (region.momenta b) j) =
      N * region.read z ((kernel 1).act (region.momenta b) j) := by
    change region.atPoint z ((kernel N).act (region.momenta b)) j =
      N * region.atPoint z ((kernel 1).act (region.momenta b)) j
    rw [(kernel N).read, (kernel 1).read, scale_kernel]
    rfl
  simp only [Region.localPair, map_sum, map_mul, h, Finset.mul_sum, mul_left_comm N]

inductive LocalOutput : (R → Wave) → Prop
  | zero : LocalOutput (fun _ => 0)
  | term (a : L) (p : Wave) : LocalOutput (fun N => mult (weighted a N) p)
  | add {Y Z : R → Wave} (h : LocalOutput Y) (g : LocalOutput Z) :
      LocalOutput (fun N => Y N + Z N)
  | scale {Y : R → Wave} (h : LocalOutput Y) (c : ℂ) :
      LocalOutput (fun N => c • Y N)

theorem LocalOutput.times {Y : R → Wave} (h : LocalOutput Y) (b : L) :
    LocalOutput (fun N => mult b (Y N)) := by
  induction h with
  | zero => simp only [map_zero]; exact .zero
  | term a p =>
    have e (N : R) : mult b (mult (weighted a N) p) = mult (weighted a N) (mult b p) :=
      LinearMap.congr_fun (mult_comm b (weighted a N)) p
    simp only [e]
    exact .term a _
  | add _ _ hy hz => simp only [map_add]; exact hy.add hz
  | scale _ c hy => simp only [map_smul]; exact hy.scale c

theorem LocalOutput.reached {Y : R → Wave} (h : LocalOutput Y) (u : Interaction) (Λ : ℝ) :
    Reach u Λ Y := by
  induction h with
  | zero => exact ⟨_,Family.fixed 0,fun N => by simp only [map_zero]; exact Family.fixed 0⟩
  | term a p => exact arbitrary_density u Λ a p
  | add _ _ hy hz => exact hy.add hz
  | scale _ c hy => exact hy.scale c

theorem comm_local (a : L) (p : Wave) :
    LocalOutput (fun N => br (gravK N) (mult a) p) := by
  refine induct_wave (fun p => LocalOutput (fun N => br (gravK N) (mult a) p))
    ?_ ?_ ?_ ?_ p
  · simp only [gravK_mul]
    exact .zero
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy
  · intro c x hx
    simp only [map_smul]
    exact hx.scale c
  · intro b x hx
    have e (N : R) : br (gravK N) (mult a) (mult b x) =
        (-2:ℂ) • mult (weighted (γ 1 a b) N) x + mult b (br (gravK N) (mult a) x) := by
      have h := LinearMap.congr_fun (gravK_double N a b) x
      rw [br_apply, LinearMap.smul_apply] at h
      rw [← gamma_multiplier]
      exact sub_eq_iff_eq_add.mp h
    simp only [e]
    exact ((LocalOutput.term _ _).scale _).add (hx.times b)

theorem normal_local (u : Interaction) (Λ : ℝ) (p : Wave) :
    LocalOutput (fun N => H u Λ N p) := by
  refine induct_wave (fun p => LocalOutput (fun N => H u Λ N p)) ?_ ?_ ?_ ?_ p
  · simp only [H_base,LinearMap.add_apply,gravK_seed,zero_add]
    exact .term (energyDensity u Λ) seed
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy
  · intro c x hx
    simp only [map_smul]
    exact hx.scale c
  · intro b x hx
    have e (N : R) : H u Λ N (mult b x) = br (gravK N) (mult b) x + mult b (H u Λ N x) := by
      have h : br (H u Λ N) (mult b) = br (gravK N) (mult b) := by
        rw [H_base, br, br, add_mul, mul_add, mult_comm]
        abel
      rw [← h, br_apply, sub_add_cancel]
    simp only [e]
    exact (comm_local b x).add (hx.times b)

/-- Both the desired input and the desired local output may be prescribed,
independently and simultaneously over the full space of lapses. -/
theorem arbitrary_graph (u : Interaction) (Λ : ℝ) (p : Wave)
    {Y : R → Wave} (hy : LocalOutput Y) :
    ∃ F : ℕ → Wave, Family F p ∧ (∀ N, Family (fun k => H u Λ N (F k)) (Y N)) ∧
      (∀ w : J → L, Family (fun k => Calculus.D (region.shift w) (F k))
        (Calculus.D (region.shift w) p)) := by
  have h := (hy.add ((normal_local u Λ p).scale (-1))).reached u Λ
  obtain ⟨F,hF,eF⟩ := h
  have hf := (Family.fixed p).add hF
  rw [add_zero] at hf
  refine ⟨_,hf,fun N => ?_,fun w => shift_family w hf⟩
  have h' := (Family.fixed (H u Λ N p)).add (eF N)
  have e (x y : Wave) : x + (y + (-1:ℂ) • x) = y := by
    apply Subtype.ext
    funext z
    change x.val z + (y.val z + (-1:ℂ)*x.val z) = y.val z
    ring
  rw [e] at h'
  simp only [map_add]
  exact h'

theorem normal_collapse (u : Interaction) (Λ : ℝ) (p : Wave) :
    ∃ F : ℕ → Wave, Family F p ∧ (∀ N, Family (fun k => H u Λ N (F k)) 0) ∧
      (∀ X, Family (fun k => D X (F k)) (D X p)) ∧
      (∀ N M, Family (fun k => S N M (F k)) (S N M p)) := by
  obtain ⟨F,hF,hH,hD⟩ := arbitrary_graph u Λ p LocalOutput.zero
  exact ⟨F,hF,hH,fun _ => hD _,fun _ _ => hD _⟩

theorem polynomial_jets (u : Interaction) (Λ : ℝ) (p : Wave)
    {Y : R → Wave} (hy : LocalOutput Y) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Sampling μ) :
    ∃ F : ℕ → Wave, JetLimit F p ∧ s.StrongJets F p ∧
      (∀ N, JetLimit (fun k => H u Λ N (F k)) (Y N) ∧
        s.StrongJets (fun k => H u Λ N (F k)) (Y N)) ∧
      (∀ w, JetLimit (fun k => Calculus.D (region.shift w) (F k)) (Calculus.D (region.shift w) p) ∧
        s.StrongJets (fun k => Calculus.D (region.shift w) (F k)) (Calculus.D (region.shift w) p)) := by
  obtain ⟨F,hF,hH,hD⟩ := arbitrary_graph u Λ p hy
  exact ⟨F,hF.jetLimit,s.family_jets hF,fun N => ⟨(hH N).jetLimit,s.family_jets (hH N)⟩,
    fun w => ⟨(hD w).jetLimit,s.family_jets (hD w)⟩⟩

#print axioms gamma_multiplier
#print axioms LocalOutput.reached
#print axioms comm_local
#print axioms normal_local
#print axioms arbitrary_graph
#print axioms normal_collapse
#print axioms polynomial_jets
end ADM.Quantum.HJ.Oscillation
