import GowdySingleDecode

/-! # Calibration with no input from either unknown area

The finite frequencies and a common small displacement coefficient are
selected from the parameter set. None depend on the requested accuracy,
confidence or the actual pair of areas.
-/
noncomputable section
namespace ADM.Gowdy.Single
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
attribute [local instance] InnerProductSpace.complexToReal
variable {A J : Type} [Fintype A] [Fintype J]
open Set

structure Design (K : Set Point) where
  sites : Finset ℕ
  first : 0 ∈ sites
  separates : ResolvesPairs sites K
  c : ℝ
  pos : 0 < c
  small : ∀ z ∈ K, ∀ i ∈ sites, ∀ a ∈ axes, |c * signal i a z| < Real.pi/2

theorem calibrate {K : Set Point} (hK : IsCompact K) (S : Finset ℕ)
    (hS : 0 ∈ S) (hs : ResolvesPairs S K) : ∃ d : Design K, d.sites = S := by
  let g := fun z => ∑ i ∈ S, ∑ a ∈ axes, |signal i a z|
  have hg : Continuous g := continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun a _ => (signal_cont i a).abs
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  let c := (Real.pi/2) / (1+|B|)
  have hc : 0 < c := by unfold c; positivity
  have he : c*(1+|B|) = Real.pi/2 := div_mul_cancel₀ _ (by positivity)
  refine ⟨⟨S,hS,hs,c,hc,?_⟩,rfl⟩
  intro z hz i hi a ha
  have hf : |signal i a z| ≤ g z := by
    apply le_trans (b:=∑ a ∈ axes, |signal i a z|)
    · exact Finset.single_le_sum (f:=fun a => |signal i a z|) (fun _ _ => abs_nonneg _) ha
    exact Finset.single_le_sum (f:=fun j => ∑ a ∈ axes, |signal j a z|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hi
  have h : g z ≤ |B| := (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hB z hz :
    |g z| ≤ B).trans (le_abs_self B))
  rw [abs_mul,abs_of_pos hc,←he]
  exact mul_lt_mul_of_pos_left (by linarith only [h,hf]) hc

theorem design {K : Set Point} (hK : IsCompact K) : Nonempty (Design K) := by
  obtain ⟨S,hS,hs⟩ := fixed_sites hK
  exact ⟨(calibrate hK S hS hs).choose⟩

namespace Design

variable {K : Set Point} (d : Design K)

abbrev Setting := ↥d.sites × ↥axes

instance setting_nonempty : Nonempty d.Setting := ⟨⟨0,d.first⟩,⟨(1,0),by simp [axes]⟩⟩

abbrev Letter := d.Setting × Bool

def readings (z : Point) (j : d.Setting) : ℝ :=
  response (d.c * signal j.1.val j.2.val z)

theorem readings_cont (j : d.Setting) : Continuous (fun z => d.readings z j) :=
  response_cont.comp (continuous_const.mul (signal_cont _ _))

theorem readings_branch {z : Point} (hz : z ∈ K) (j : d.Setting) :
    0 < d.readings z j ∧ d.readings z j ≤ 1/2 :=
  ⟨response_pos (d.small z hz _ j.1.property _ j.2.property),
    (le_abs_self _).trans (response_bound _)⟩

def code : Code d.Letter K where
  pred z := model (d.readings z)
  cont := model_cont d.readings d.readings_cont
  sep z hz w hw he := by
    have h := model_inj (d.readings_branch hz) (d.readings_branch hw) he
    refine d.separates z hz w hw ?_
    intro i hi a ha
    exact response_sq d.pos (d.small z hz i hi a ha) (d.small w hw i hi a ha)
      (congrFun h (⟨i,hi⟩,⟨a,ha⟩))

def tests (r : ℝ) (j : d.Setting) : Dial Physical.fixed :=
  dial j.1.val j.2.val (d.c/r)

def device (r : ℝ) : Instrument d.Letter Physical.fixed :=
  trial (d.tests r)

def launch (r : ℝ) : Physical.fixed := prepared d.sites r
def measure (r : ℝ) (n : ℕ) : Instrument (Tape d.Letter n) Physical.fixed :=
  shots (d.device r) n

def disturbance (z : Point) :=
  mix d.Setting ^ 2 * ∑ j : d.Setting, 4 * cost j.1.val j.2.val d.c z

theorem disturbance_cont : Continuous d.disturbance :=
  continuous_const.mul (continuous_finset_sum _ (fun _ _ => continuous_const.mul (cost_cont _ _ _)))

theorem device_error (z : Point) {r : ℝ} (hr : 1 ≤ r) :
    err (d.device r) (d.code.pred z) (output d.sites r z) ≤ d.disturbance z / r := by
  refine (trial_err (d.tests r) (d.readings z) (output d.sites r z)).trans ?_
  unfold disturbance
  rw [mul_div_assoc,Finset.sum_div]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (approximate hr z j.1.property j.2.val d.c) (by norm_num)

end Design

#print axioms calibrate
#print axioms Design.code
#print axioms Design.device_error

end ADM.Gowdy.Single
