import TorusShellOrbit

/-! # Uniform failure of identity confinement and bounded common-orbit error -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


/-- The cutoff keeps all nonzero wave blocks of cost at most n and the five shears.
No partially filled last shell is assumed. -/
def retained (n : ℝ) : Set Site := {i | cost i ≤ n}

theorem critical_confined (x : ↥neutral) (hx : ‖x‖ = 1) {h n C a : ℝ} (hh : 0 < h)
    (hn : Critical h n C) (ha : 0 < a) :
    physical x h (confined b ρ (retained n) a) ≤ boundAt C (a/2) n := by
  refine critical b ρ x hx hh hn (half_pos ha).le 0 (orbit_meas b ρ _ _ _ _) ?_
  intro z hz i _ hi
  obtain ⟨hq,hp⟩ := (confined_iff b ρ (retained n) a z).mp hz
  rw [Pi.zero_apply,sub_zero,selected,show (a/2)^2 = a^2/4 by ring]
  split
  · exact hp.2 i hi
  exact hq.2 i hi

/-- The translated reference can be chosen after observing the entire sample.
The bound assumes only the stated uniform block margin. -/
theorem critical_orbit (x : ↥neutral) (hx : ‖x‖ = 1) {h n C a M : ℝ} (hh : 0 < h)
    (hn : Critical h n C) (ha : 0 < a) (hM : 0 ≤ M) {q p : Slots}
    (hq : ∀ i, sqLength (q.2 i) ≤ (a/4)^2) (hp : ∀ i, sqLength (p.2 i) ≤ (a/4)^2) :
    physical x h (orbitTest b ρ (retained n) (M*a) q p) ≤
      boundAt C ((M+1/4)*a) n := by
  rw [show (M+1/4)*a = M*a + a/4 by ring]
  refine critical b ρ x hx hh hn (by positivity) 0 (orbit_meas b ρ _ _ _ _) ?_
  intro z hz i _ hi
  rw [Pi.zero_apply,sub_zero]
  exact orbit_block b ρ (by positivity) (by positivity) hz hi (hq i) (hp i)

theorem escape_uniform {n : ℝ → ℝ} {C a M : ℝ}
    (hn : ∀ᶠ h in 𝓝[>] (0:ℝ), Critical h (n h) C)
    (ha : 0 < a) (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
      (x : ↥neutral), ‖x‖ = 1 →
      physical x h (confined b ρ (retained (n h)) a) < ε ∧
      ∀ (q p : Slots), (∀ i, sqLength (q.2 i) ≤ (a/4)^2) →
      (∀ i, sqLength (p.2 i) ≤ (a/4)^2) →
      physical x h (orbitTest b ρ (retained (n h)) (M*a) q p) < ε := by
  have hf (R : ℝ) := ((boundAt_limit C R).comp
    (critical_tendsto_atTop hn)).eventually (gt_mem_nhds hε)
  filter_upwards [self_mem_nhdsWithin,hn,hf (a/2),hf ((M+1/4)*a)] with h hh hnh ht he
  intro b ρ x hx
  refine ⟨(critical_confined b ρ x hx hh hnh ha).trans_lt ht,fun q p hq hp => ?_⟩
  exact (critical_orbit b ρ x hx hh hnh ha hM hq hp).trans_lt he

#print axioms escape_uniform

end ADM.Quantum.AntiWick.Infinite.Shell
