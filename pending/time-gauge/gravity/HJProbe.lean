import HJWeakModes

/-! # Oscillatory probes on the polynomial domain

A fixed wave may be multiplied by two smeared volumes. This preserves
the domain at every frequency. The same sequence is tested against
every shift and every normal.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

def probe (a : R) (p : Wave) (k : ℕ) : Wave :=
  mult (tag a k) (mult (tag 1 k) p)

def residue (N a : R) (p : Wave) : Wave :=
  (3/8 : ℂ) • mult (smearedVolume (N*a)) p

theorem probe_zero (a : R) (p : Wave) (z : Q) :
    Tendsto (fun k => (probe a p k).val z) atTop (𝓝 0) := by
  simpa only [probe, mult_apply, Complex.ofReal_zero, zero_mul] using
    (cast_tendsto (weak_tag a z)).mul ((cast_tendsto (weak_tag 1 z)).mul_const (p.val z))

private theorem pass (A : Module.End ℂ Wave) (b : L) (p : Wave) (z : Q) :
    (A (mult b p)).val z =
      (br A (mult b) p).val z + (region.calculus.value z b:ℂ) * (A p).val z := by
  rw [br_apply, Submodule.coe_sub, Pi.sub_apply, mult_apply, sub_add_cancel]

/-- Only the second commutator can survive in the limit. -/
theorem probe_limit (A : Module.End ℂ Wave) (a : R) (p : Wave) (z : Q) (y : ℂ)
    (hb : ∀ b, Tendsto (fun k => (br A (mult (tag b k)) p).val z) atTop (𝓝 0))
    (h₂ : Tendsto (fun k => (br (br A (mult (tag a k))) (mult (tag 1 k)) p).val z)
      atTop (𝓝 y)) :
    Tendsto (fun k => (A (probe a p k)).val z) atTop (𝓝 y) := by
  have h₁ := (cast_tendsto (weak_tag 1 z)).mul (hb a)
  have h₀ := (cast_tendsto (weak_tag a z)).mul
    ((hb 1).add ((cast_tendsto (weak_tag 1 z)).mul_const ((A p).val z)))
  simp only [probe, pass]
  simpa only [Complex.ofReal_zero, zero_mul, add_zero] using (h₂.add h₁).add h₀

theorem shift_mult (s : region.calculus.Shift) (a : L) :
    br (Calculus.D s) (mult a) = -Complex.I • mult (s.S a) := by
  apply LinearMap.ext
  intro p
  obtain ⟨p,q,rfl⟩ := Domain.cases _ p
  apply Subtype.ext
  funext z
  rw [br_apply, mult_wave, LinearMap.smul_apply, Calculus.D_wave, Calculus.D_wave]
  change -Complex.I * Domain.amp _ _ _ z - (mult a _).val z =
    -Complex.I * (mult _ _).val z
  rw [mult_apply, mult_apply]
  simp [Domain.wave, Domain.amp]
  ring

theorem shift_probe (s : region.calculus.Shift) (a : R) (p : Wave) (z : Q) :
    Tendsto (fun k => (Calculus.D s (probe a p k)).val z) atTop (𝓝 0) := by
  apply probe_limit
  · intro b
    have h : Tendsto (fun k => region.calculus.value z (s.S (tag b k))) atTop (𝓝 0) := by
      simp only [s.value]
      exact weak_momentum b z (s.X z)
    simp only [shift_mult, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul, mult_apply]
    simpa only [Complex.ofReal_zero, zero_mul, mul_zero] using
      ((cast_tendsto h).mul_const (p.val z)).const_mul (-Complex.I)
  · have e (k : ℕ) : br (br (Calculus.D s) (mult (tag a k))) (mult (tag 1 k)) = 0 := by
      rw [shift_mult, br, smul_mul_assoc, mul_smul_comm, mult_comm]
      exact sub_self (-Complex.I • (mult (tag 1 k) * mult (s.S (tag a k))))
    simp only [e, LinearMap.zero_apply, Submodule.coe_zero, Pi.zero_apply]
    exact tendsto_const_nhds

theorem D_probe (X : Vec R) (a : R) (p : Wave) (z : Q) :
    Tendsto (fun k => (D X (probe a p k)).val z) atTop (𝓝 0) :=
  shift_probe (tangent X) a p z

theorem S_probe (N M a : R) (p : Wave) (z : Q) :
    Tendsto (fun k => (S N M (probe a p k)).val z) atTop (𝓝 0) :=
  shift_probe (deform N M) a p z

#print axioms probe_zero
#print axioms probe_limit
#print axioms shift_probe
#print axioms D_probe
#print axioms S_probe
end ADM.Quantum.HJ.Oscillation
