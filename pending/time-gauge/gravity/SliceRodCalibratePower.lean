import SliceRodStripe

/-! # A momentum reading with the very same gravitational origin -/
noncomputable section
namespace ADM.Slice.Rod.StripeClock

open Quantum TorusSpace Filter Set
open scoped Topology Real ContDiff
open TorusAtlas (Atlas Gauge Ball weaken)
open TorusAtlas.Clip (Labels Window)
open NeutralPoint (Equivariant orbit_eval)
open AntiWick.Infinite (neutral AllMode)
open AntiWick.Infinite.Packet (Initialized Localized)
open Osgood (Detector Propagates packetState UniformZero)
open Osgood.Pair
open Motion.Moving (gain gain_pos gain_cap Segment Corresponds Speed LocalBounds)
open Real (exp)
open TorusAtlas

set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700

variable {s c a T ε H p : ℝ} {u : Atlas s c}
    {d : TorusAtlas.State} {γ : ℝ → TorusAtlas.State} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}
variable {us : Atlas s (-4*H)}

def power (d : TorusAtlas.State) := avg (mom d * gap (mom d))

theorem power_smooth (hd : Ball s u.t d) : ContDiffAt ℝ 2 power d := by
  have he := Stripe.smooth_avg ((jointK hd.relaxed).mul (joint_gap (jointK hd.relaxed)))
  apply (he.comp d weaken.contDiff.contDiffAt).congr_of_eventuallyEq
  filter_upwards [hd.nhds] with e h
  simp only [Function.comp_apply,weakK_eq h,power]

theorem launch_power (s H p : ℝ) :
    power (Stripe.data s H p) = (2 * H * exp (3*s))^2 * p^2 := by
  rw [power,launch_K,gap,translate_smul,← smul_sub,← gap,gap_wave,smul_mul_assoc,
    mul_smul_comm,mul_smul_comm,← pow_two,map_smul,map_smul,map_smul,Stripe.wave_mass]
  simp only [smul_eq_mul,Stripe.mass]
  ring

variable (β ρ) (w : Window us a)

def kDiff (z : Labels) : ℝ :=
  eval 0 (Kfield β ρ w z) - eval halfTurn (Kfield β ρ w z)

theorem kDiff_cont : Continuous (kDiff β ρ w) :=
  (K_cont β ρ w 0).sub (K_cont β ρ w halfTurn)

theorem kDiff_bound : ∃ C : ℝ, ∀ z, |kDiff β ρ w z| ≤ C := by
  obtain ⟨C,hc⟩ := K_bound β ρ w 0
  obtain ⟨D,hd⟩ := K_bound β ρ w halfTurn
  exact ⟨C+D,fun z => (abs_sub _ _).trans (add_le_add (hc z) (hd z))⟩

/-- The momentum difference uses the origin of the signed time detector. -/
def kProbe : Detector where
  value := (origin β ρ w).score (kDiff β ρ w)
  measurable := ((origin β ρ w).score_cont (kDiff_cont β ρ w)).measurable
  cap := (origin β ρ w).price * (kDiff_bound β ρ w).choose
  bounded := (origin β ρ w).score_le (kDiff_bound β ρ w).choose_spec
  invariant := (origin β ρ w).score_inv (kDiff_cont β ρ w)

theorem kProbe_eq (z : Labels) :
    (kProbe β ρ w).value z = κ β ρ w * power (Stripe.decode β ρ w z) := by
  let F := fun y => density (κ β ρ w) (Kfield β ρ w y) * gap (Kfield β ρ w y)
  have ht : Equivariant (fun z => gap (Kfield β ρ w z)) := by
    intro j τ y
    exact (congrArg₂ (· - ·) (K_turn β ρ w j τ y)
      (Rod.shifted (K_turn β ρ w) halfTurn j τ y)).trans (translate_sub _ _ _).symm
  have h : Equivariant F := by
    intro j τ y
    exact (congrArg₂ (· * ·) (centered (K_turn β ρ w) (κ β ρ w) j τ y)
      (ht j τ y)).trans (translate_mul _ _ _).symm
  have he : (fun y => (origin β ρ w).p y * kDiff β ρ w y) = fun y => eval 0 (F y) := by
    funext y
    dsimp only [F]
    rw [map_mul,density_eval,gap,map_sub,eval_translate,zero_add]
    rfl
  change (origin β ρ w).score (kDiff β ρ w) z = _
  rw [Origin.score,he,orbit_eval h 0 z]
  dsimp only [F]
  rw [Kfield_eq]
  let y := Stripe.decode β ρ w z
  have hz : avg (gap (mom y)) = 0 := by rw [gap,map_sub,avg_translate,sub_self]
  rw [density,add_mul,one_mul,smul_mul_assoc,sub_mul,smul_mul_assoc,one_mul,
    map_add,map_smul,map_sub,map_smul,hz,smul_zero,sub_zero,zero_add]
  rfl

def kMeter : Detector := (kProbe β ρ w).scale (gain (kProbe β ρ w))

theorem kMeter_cap : (kMeter β ρ w).cap ≤ 1 := gain_cap _

theorem kMeter_cont : Continuous (kMeter β ρ w).value :=
  continuous_const.mul ((origin β ρ w).score_cont (kDiff_cont β ρ w))

def kSignal (γ : ℝ → TorusAtlas.State) (t : ℝ) : ℝ :=
  gain (kProbe β ρ w) * (κ β ρ w * power (γ t))

theorem kMeter_label (q : Segment us a T ε γ) {t : ℝ} (ht : |t| ≤ T) :
    (kMeter β ρ w).value (Motion.label β ρ γ t) = kSignal β ρ w γ t := by
  have hq : ‖(γ t).2.1‖ ≤ a/4 := (norm_fst_le _).trans (q.small t ht)
  have hy : ‖(γ t).2.2‖ ≤ a/4 := (norm_snd_le _).trans (q.small t ht)
  change gain (kProbe β ρ w) * (kProbe β ρ w).value (Motion.label β ρ γ t) = _
  rw [kProbe_eq,Motion.label,Stripe.recover β ρ w hq hy]
  rfl

def kScale : ℝ := gain (kProbe β ρ w) * κ β ρ w * (2 * H * exp (3*s))^2

theorem kScale_pos : 0 < kScale β ρ w := by
  have h := Stripe.branch us
  have hg := gain_pos (kProbe β ρ w)
  have hk := κ_pos β ρ w
  unfold kScale
  positivity

theorem kSignal_zero (hi : γ 0 = Stripe.data s H p) :
    kSignal β ρ w γ 0 = kScale β ρ w * p^2 := by
  rw [kSignal,hi,launch_power,kScale]
  ring

#print axioms power_smooth
#print axioms launch_power
#print axioms kProbe_eq
#print axioms kMeter_label
#print axioms kSignal_zero
end ADM.Slice.Rod.StripeClock
