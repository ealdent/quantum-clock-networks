import TorusQuadraticCore

/-! Successive total-number shells of width two, including the infinitely
many possible spectator sites. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open AntiWick (basis basis_left basis_right)
open AntiWick.Infinite (AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
open ContinuousLinearMap (adjoint)
variable {x y : Space} {n N d : ℕ} {i j : AllMode} {μ : AllOcc}
namespace Essential
variable {m : ℕ} {A : Finset Site} {x' y' : Space}

def stop (n : ℕ) (x : Space) : Space := by
  let f (μ : AllOcc) : ℂ := if μ.card ≤ 2*n then x μ else 0
  have h : Summable fun μ => ‖f μ‖^2 := by
    refine Summable.of_nonneg_of_le (fun μ => sq_nonneg _)
      (fun μ => ?_) (fock_mass x).summable
    unfold f
    split <;> simp
  exact ⟨f, memℓp_gen (by simpa using h)⟩

theorem stop_apply (n : ℕ) (x : Space) (μ : AllOcc) :
    stop n x μ = if μ.card ≤ 2*n then x μ else 0 := rfl

theorem stop_cap (n : ℕ) (x : Space) : ParticleCap (stop n x) (2*n) := by
  intro μ h
  by_contra hn
  exact h (if_neg hn)

theorem stop_le (n : ℕ) (x : Space) : ‖stop n x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq (hasSum_le (fun μ => ?_) (fock_mass (stop n x))
    (fock_mass x)) (norm_nonneg _)
  rw [stop_apply]
  split <;> simp

theorem stop_inner (n : ℕ) (x y : Space) :
    ⟪stop n x,y⟫_ℂ = ⟪x,stop n y⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact tsum_congr fun μ => by rw [stop_apply,stop_apply]; split <;> simp

theorem stop_fix (hx : ParticleCap x n) (hm : n ≤ 2*m) :
    stop m x = x := by
  apply lp.ext
  funext μ
  rw [stop_apply]
  by_cases h : x μ = 0
  · simp [h]
  rw [if_pos ((hx μ h).trans hm)]

def shell (n : ℕ) (x : Space) := stop (n+1) x - stop n x

theorem shell_orth (n : ℕ) (x : Space) (hy : ParticleCap y (2*n)) :
    ⟪shell n x,y⟫_ℂ = 0 := by
  rw [shell,inner_sub_left,stop_inner,stop_inner,stop_fix hy (by omega),stop_fix hy le_rfl,sub_self]

theorem shell_sq (n : ℕ) (x : Space) :
    ‖shell n x‖^2 = ‖stop (n+1) x‖^2 - ‖stop n x‖^2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (shell_orth n x (stop_cap n x))
  rw [show shell n x + stop n x = stop (n+1) x from sub_add_cancel _ _] at h
  simp only [sq]
  exact eq_sub_of_add_eq h.symm

theorem shell_summable (x : Space) : Summable (fun n => ‖shell n x‖^2) := by
  refine summable_of_sum_range_le (c:=‖x‖^2) (fun _ => sq_nonneg _) fun n => ?_
  simp only [shell_sq]
  rw [Finset.sum_range_sub (fun j => ‖stop j x‖^2)]
  exact (sub_le_self _ (sq_nonneg _)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (stop_le n x) _)

theorem stop_tendsto (x : Space) : Tendsto (fun n => stop n x) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F,hF⟩ := ((fock_mass x).eventually (lt_mem_nhds
    (sub_lt_self _ (sq_pos_of_pos hε)))).exists
  filter_upwards [eventually_ge_atTop (F.sup Multiset.card)] with n hn
  have he : ∑ μ ∈ F, ‖x μ‖^2 ≤ ‖stop n x‖^2 := by
    have h := (fock_mass (stop n x)).summable.sum_le_tsum F (fun _ _ => sq_nonneg _)
    rw [(fock_mass _).tsum_eq] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun μ hμ => ?_)) h
    rw [stop_apply,if_pos ((Finset.le_sup (f:=Multiset.card) hμ).trans (by omega))]
  rw [dist_eq_norm, norm_sub_rev]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  have h := stop_inner n x (stop n x)
  rw [stop_fix (stop_cap n x) le_rfl] at h
  rw [norm_sub_sq (𝕜:=ℂ),← h,inner_self_eq_norm_sq]
  linarith only [hF,he]

#print axioms stop_tendsto
#print axioms shell_summable
end Essential
end ADM.Quantum.Osgood.Quadratic
