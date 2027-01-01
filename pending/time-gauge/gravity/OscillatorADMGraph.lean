import OscillatorADMAction

/-! # Intrinsic normal graph closure on Einstein test waves -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Filter
open scoped Topology InnerProductSpace
open HalfFock (P embed Space)
open HalfFock.Oscillator (generator)
open HalfFock.Oscillator.Profile (Positive Solution)
open HalfFock.Oscillator.Approx
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace WaveGraph
variable {m c : ℝ} {σ : R} {F : R → P} {Ψ : R → Space}


/-- Both norms are on slices of actual waves. Only test membership enters
the definition. No profile representation is part of the approximation data. -/
def Fits (hm : 0 < m) (c : ℝ) (Ψ : R → Space) (v : tests m)
    (hs : Positive σ) (r : R) (ε : ℝ) : Prop :=
  ‖value hm hs v - Ψ σ‖ < ε ∧ ‖action hm c hs r v‖ < ε

theorem fits_iff (hm : 0 < m) (c : ℝ) (Ψ : R → Space) {v : tests m}
    (h : Cylinder m v.val F) (hs : Positive σ) (r : R) (ε : ℝ) :
    Fits hm c Ψ v hs r ε ↔ Fit m (rateH c) Ψ F σ r ε := by
  rw [Fits,value_eq hm hs h,action_eq hm c hs r h]
  exact ⟨fun ⟨a,b⟩ => ⟨a,b⟩,fun e => ⟨e.value,e.equation⟩⟩

def Closure (hm : 0 < m) (c : ℝ) (Ψ : R → Space) : Prop :=
  ∀ (W : Submodule ℝ R) [FiniteDimensional ℝ W] (K : Band) (M ε : ℝ), 0 < ε →
    ∃ v : tests m, ∀ x : Sample K M, x.σ ∈ W → x.r ∈ W → Fits hm c Ψ v x.positive x.r ε

theorem transfer (hm : 0 < m) (c : ℝ) (Ψ : R → Space) :
    Closure hm c Ψ ↔ GraphClosure m (rateH c) Ψ := by
  constructor
  · intro a W _ K M ε he
    obtain ⟨v,b⟩ := a W K M ε he
    exact ⟨sectionOf v,(joint v).section_mem,fun x h k =>
      (fits_iff hm c Ψ (joint v) x.positive x.r ε).mp (b x h k)⟩
  intro a W _ K M ε he
  obtain ⟨F,hf,b⟩ := a W K M ε he
  exact ⟨lift m hf,fun x h k =>
    (fits_iff hm c Ψ (lift_spec m hf) x.positive x.r ε).mpr (b x h k)⟩

theorem closure_solution (hm : 0 < m) (hc : rateH c ≠ 0) :
    Closure hm c Ψ ↔ Solution m (rateH c) Ψ :=
  (transfer hm c Ψ).trans (closure_iff hc).symm

/-- The family is chosen before the span, band, direction or tolerance. -/
def Convergent {ι : Type} (l : Filter ι) (hm : 0 < m) (c : ℝ) (Ψ : R → Space)
    (v : ι → tests m) (W : Submodule ℝ R) : Prop :=
  ∀ (K : Band) (M ε : ℝ), 0 < ε → ∀ᶠ i in l, ∀ x : Sample K M,
    x.σ ∈ W → x.r ∈ W → Fits hm c Ψ (v i) x.positive x.r ε

theorem lift_converges {ι : Type} {l : Filter ι} {A : ι → R → P}
    {W : Submodule ℝ R} (hm : 0 < m) (h : ∀ i, Section (A i))
    (a : Converges l A m (rateH c) Ψ W) :
    Convergent l hm c Ψ (fun i => lift m (h i)) W := by
  intro K M ε he
  filter_upwards [a K M ε he] with i hi x hσ hr
  exact (fits_iff hm c Ψ (lift_spec _ _) x.positive x.r ε).mpr (hi x hσ hr)

theorem net_solution (hm : 0 < m) (hc : rateH c ≠ 0) :
    Solution m (rateH c) Ψ ↔ ∃ v : Index → tests m,
      ∀ (W : Submodule ℝ R) [FiniteDimensional ℝ W], Convergent refinement hm c Ψ v W := by
  constructor
  · intro u
    obtain ⟨A,h,b⟩ := (net_iff hc).mp u
    exact ⟨fun i => lift m (h i),fun W _ => lift_converges hm h (b W)⟩
  rintro ⟨v,h⟩
  apply (closure_solution hm hc).mp
  intro W _ K M ε he
  obtain ⟨i,hi⟩ := (h W K M ε he).exists
  exact ⟨v i,hi⟩

theorem seq_solution (hm : 0 < m) (u : Solution m (rateH c) Ψ)
    (W : Submodule ℝ R) [FiniteDimensional ℝ W] :
    ∃ v : ℕ → tests m, Convergent atTop hm c Ψ v W := by
  obtain ⟨A,h,b⟩ := Hilbert.seq u W
  exact ⟨fun i => lift m (h i), lift_converges hm h b⟩

#print axioms transfer
#print axioms closure_solution
#print axioms net_solution
#print axioms seq_solution
end WaveGraph
end ADM.Quantum.Response
