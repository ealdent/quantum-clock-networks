import HJVolumeSeries

/-! # Pointwise limits of the volume-phase approximants for the ADM operators -/
noncomputable section
namespace ADM.Quantum.HJ.VolumeSeries
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

variable (c Λ : ℝ) (N Lp : R) (X : Vec R) (p : Wave) (z : Q)

/-- The uncentred phase. Subtracting a reference volume from the exponent
would simply scale the input and all displayed output limits by a constant. -/
def phase (c : ℝ) (z : Q) : ℂ := Complex.exp (Complex.I * (c:ℂ) * (volume.val z:ℂ))

theorem H_sum :
    HasSum (fun n : ℕ => (Complex.I * (c:ℂ))^n / (n.factorial : ℂ) *
      (H (Interaction.const 0) Λ N ((B^n) p)).val z)
      (phase c z * (shift (Complex.I * (c:ℂ)) (H (Interaction.const 0) Λ N) p).val z) :=
  operator_sum _ p z _ (H_third Λ N metric.v metric.v metric.v)

theorem D_sum :
    HasSum (fun n : ℕ => (Complex.I * (c:ℂ))^n / (n.factorial : ℂ) *
      (D X ((B^n) p)).val z) (phase c z * (D X p).val z) :=
  comm_sum _ p z _ (D_volume_mult X)

theorem S_sum :
    HasSum (fun n : ℕ => (Complex.I * (c:ℂ))^n / (n.factorial : ℂ) *
      (S N Lp ((B^n) p)).val z) (phase c z * (S N Lp p).val z) :=
  comm_sum _ p z _ (S_volume_mult N Lp)

theorem shift_eq (h : c^2 = 16*Λ/3) :
    shift (Complex.I * (c:ℂ)) (H (Interaction.const 0) Λ N) = deformed c 1 N := by
  rw [deformed, one_smul]
  exact (tilted_eq c N Λ (by rw [h]; ring)).symm

theorem H_sum_branch (h : c^2 = 16*Λ/3) :
    HasSum (fun n : ℕ => (Complex.I * (c:ℂ))^n / (n.factorial : ℂ) *
      (H (Interaction.const 0) Λ N ((B^n) p)).val z)
      (phase c z * (deformed c 1 N p).val z) := by
  rw [← shift_eq c Λ N h]
  exact H_sum c Λ N p z

/-- At a common cutoff the input, both types of shift and every normal
converge at each smooth configuration. Only these particular sequences are used. -/
theorem graph_limits (h : c^2 = 16*Λ/3) :
    let f := approx (Complex.I * (c:ℂ)) p
    Tendsto (fun k => (f k).val z) atTop (𝓝 (phase c z * p.val z)) ∧
    Tendsto (fun k => (H (Interaction.const 0) Λ N (f k)).val z) atTop
      (𝓝 (phase c z * (deformed c 1 N p).val z)) ∧
    Tendsto (fun k => (D X (f k)).val z) atTop (𝓝 (phase c z * (D X p).val z)) ∧
    Tendsto (fun k => (S N Lp (f k)).val z) atTop (𝓝 (phase c z * (S N Lp p).val z)) := by
  exact ⟨tendsto_wave p z _, tendsto_of_sum _ p z _ _ (H_sum_branch c Λ N p z h),
    tendsto_of_sum _ p z _ _ (D_sum c X p z), tendsto_of_sum _ p z _ _ (S_sum c N Lp p z)⟩

#print axioms H_sum
#print axioms D_sum
#print axioms S_sum
#print axioms shift_eq
#print axioms H_sum_branch
#print axioms graph_limits
end ADM.Quantum.HJ.VolumeSeries
