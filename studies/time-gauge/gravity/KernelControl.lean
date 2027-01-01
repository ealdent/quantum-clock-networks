import KernelControlWave
import KernelControlTrace

/-! # A graph criterion for the smooth ADM normal

A common spatial modulus on the regular kernels, plus convergence of
values and separated second variations, excludes a spurious normal
output. The separation in the regulator can tend to zero concurrently.
-/
noncomputable section
namespace ADM.Quantum.KernelControl
open TorusSpace Wheeler Filter HJ HJ.Oscillation
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

/-- This is an actual derivative test of the function on configurations.
The spatial directions v and w are fixed as the index tends to infinity. -/
def TestedAt (z : Q) (F : ℕ → Wave) (p : Wave) : Prop :=
  Tendsto (fun n => (F n).val z) atTop (𝓝 (p.val z)) ∧
    ∀ v w : Fields J, Separated v w →
      Tendsto (fun n => iterated (F n).val [v,w] z) atTop (𝓝 (iterated p.val [v,w] z))

theorem tested_of_jetLimit {F : ℕ → Wave} {p : Wave} (h : JetLimit F p) (z : Q) :
    TestedAt z F p := ⟨h [] z,fun v w _ => h [v,w] z⟩

variable (u : Interaction) (Λ : ℝ) (N : R) (z : Q)

theorem split_zero (p : Wave) : splitNormal N z u Λ 0 p = (H u Λ N p).val z := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  rw [splitNormal,Region.splitOperator_wave,Region.splitH_zero,Region.splitH_zero,
    H,Calculus.H_wave]
  rfl

/-- Joint convergence at a prescribed separation a. In particular
no relative rate is required when both the regulator and the
configuration-test errors go to zero. -/
theorem moving_split {F : ℕ → Wave} {p : Wave} {d : ℕ → Point} {a : Point}
    (h : TestedAt z F p)
    (he : ∀ i j : J, ∀ x : Point, EquicontinuousAt (fun n => regular z (F n) i j) (x,x+a))
    (hd : Tendsto d atTop (𝓝 a)) :
    Tendsto (fun n => splitNormal N z u Λ (d n) (F n))
      atTop (𝓝 (splitNormal N z u Λ a p)) := by
  obtain ⟨A,B,rfl⟩ := Domain.cases _ p
  choose f g hfg using fun n => Domain.cases _ (F n)
  rw [funext hfg] at h he ⊢
  simp only [TestedAt,wave_apply,second_wave,tendsto_join] at h
  simp only [regular_wave] at he
  have hr := split_limit N z (G := A) (F := f)
    (fun v w hvw => (h.2 v w hvw).1) (fun i j x => (equi_join (he i j x)).1)
    hd (potentialDensity u Λ N) h.1.1
  have hi := split_limit N z (G := B) (F := g)
    (fun v w hvw => (h.2 v w hvw).2) (fun i j x => (equi_join (he i j x)).2)
    hd (potentialDensity u Λ N) h.1.2
  simp only [splitNormal,Region.splitOperator_wave]
  exact tendsto_join.mpr ⟨hr,hi⟩

theorem vanishing_split {F : ℕ → Wave} {p : Wave} {d : ℕ → Point}
    (h : TestedAt z F p) (he : ControlledAt z F) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => splitNormal N z u Λ (d n) (F n))
      atTop (𝓝 ((H u Λ N p).val z)) := by
  rw [← split_zero]
  exact moving_split u Λ N z h (fun i j x => by rw [add_zero]; exact he i j x) hd

/-- At this single configuration, neither a first derivative limit nor
a test at another configuration is necessary. -/
theorem normal_limit {F : ℕ → Wave} {p : Wave}
    (h : TestedAt z F p) (he : ControlledAt z F) :
    Tendsto (fun n => (H u Λ N (F n)).val z) atTop (𝓝 ((H u Λ N p).val z)) := by
  simpa only [split_zero] using
    vanishing_split u Λ N z h he (d := fun _ => 0) tendsto_const_nhds

#print axioms split_zero
#print axioms moving_split
#print axioms vanishing_split
#print axioms normal_limit
end ADM.Quantum.KernelControl
