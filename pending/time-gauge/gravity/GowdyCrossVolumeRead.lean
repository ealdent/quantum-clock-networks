import GowdyCrossVolumeIntegral

/-! # Recovering positive time from a volume measurement

The physical measurement is positive. Taking its logarithm and applying
the inverse clock determines the log time with Lipschitz constant 4/3.
Exponentiating gives the unique positive areal time. -/

noncomputable section
namespace ADM.Gowdy.Cross.Volume
open Real Filter Set
open scoped Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

variable {L s t : ℝ} {p : ℝ × ℝ} {φ ψ γ : Field}

theorem positive_bijection {v : ℝ → ℝ} (hv : ∀ t, 0 < t → 0 < v t)
    (h : Clock (fun τ => log (v (exp τ)))) :
    StrictMonoOn v (Ioi 0) ∧ BijOn v (Ioi 0) (Ioi 0) := by
  have hm : StrictMonoOn v (Ioi 0) := by
    intro a ha b hb hab
    have he := h.strict (log_lt_log (show 0 < a from ha) hab)
    rw [exp_log ha,exp_log hb] at he
    exact (log_lt_log_iff (hv a ha) (hv b hb)).mp he
  refine ⟨hm,fun t ht => hv t ht,hm.injOn,?_⟩
  intro y hy
  obtain ⟨x,hx⟩ := h.onto (log y)
  refine ⟨exp x,exp_pos x,?_⟩
  simpa only [exp_log (hv _ (exp_pos x)),exp_log (show 0 < y from hy)] using congrArg exp hx

theorem V_bijection (hL : 0 < L) (hφ : Smooth2 φ) (hγ : Smooth2 γ)
    (h : Equations φ ψ γ) :
    StrictMonoOn (V L φ γ) (Ioi 0) ∧ BijOn (V L φ γ) (Ioi 0) (Ioi 0) :=
  positive_bijection (fun _ ht => V_pos hL hφ hγ ht) (clock hL hφ hγ h)

theorem rho_bijection (hL : 0 < L) (hφ : Smooth2 φ) (hγ : Smooth2 γ)
    (h : Equations φ ψ γ) (x : ℝ) :
    StrictMonoOn (fun t => rho L φ γ (t,x)) (Ioi 0) ∧
    BijOn (fun t => rho L φ γ (t,x)) (Ioi 0) (Ioi 0) :=
  positive_bijection (fun _ ht => rho_pos hL φ γ ht) (point_clock hL hφ hγ h x)

def timeOf (L : ℝ) (φ γ : Field) (v : ℝ) :=
  exp (Function.invFun (G L φ γ) (log v))

theorem timeOf_pos (L : ℝ) (φ γ : Field) (v : ℝ) : 0 < timeOf L φ γ v := exp_pos _

theorem timeOf_V (hL : 0 < L) (hφ : Smooth2 φ) (hγ : Smooth2 γ)
    (h : Equations φ ψ γ) (ht : 0 < t) :
    timeOf L φ γ (V L φ γ t) = t := by
  have hv : log (V L φ γ t) = G L φ γ (log t) := by rw [G,exp_log ht]
  rw [timeOf,hv,(clock hL hφ hγ h).recover,exp_log ht]

theorem V_timeOf (hL : 0 < L) (hφ : Smooth2 φ) (hγ : Smooth2 γ)
    (h : Equations φ ψ γ) {v : ℝ} (hv : 0 < v) :
    V L φ γ (timeOf L φ γ v) = v := by
  have he : log (V L φ γ (timeOf L φ γ v)) = log v := (clock hL hφ hγ h).read _
  exact log_injOn_pos (V_pos hL hφ hγ (timeOf_pos _ _ _ _)) hv he

theorem timeOf_stability (hL : 0 < L) (hφ : Smooth2 φ) (hγ : Smooth2 γ)
    (h : Equations φ ψ γ) (v w : ℝ) :
    |log (timeOf L φ γ v) - log (timeOf L φ γ w)| ≤ 4/3 * |log v - log w| := by
  have hc := clock hL hφ hγ h
  have he := hc.stability (Function.invFun (G L φ γ) (log v)) (Function.invFun (G L φ γ) (log w))
  rw [hc.read,hc.read] at he
  simpa only [timeOf,log_exp] using he

#print axioms positive_bijection
#print axioms V_bijection
#print axioms rho_bijection
#print axioms timeOf
#print axioms timeOf_pos
#print axioms timeOf_V
#print axioms V_timeOf
#print axioms timeOf_stability

end ADM.Gowdy.Cross.Volume
