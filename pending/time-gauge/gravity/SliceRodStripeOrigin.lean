import SliceRodStripeFields

/-! # A normalized state-dependent spatial origin and two relative offsets -/
noncomputable section
namespace ADM.Slice.Rod.StripeClock

open Quantum TorusSpace Filter Set
open scoped Topology Real ContDiff
open TorusAtlas (Atlas Gauge Ball Coord weaken frame cutoff project includeFinite)
open TorusAtlas.Clip (Labels Window domain compactSet mem_compactSet compact_subset)
open TorusAtlas.Local (JointAt)
open LatticeCharge (Site)
open NeutralPoint (Equivariant orbit_eval)
open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Packet (Initialized Localized)
open Osgood (Detector)
open Real (exp)
open TorusAtlas

set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700

variable {s c a T ε H p : ℝ} {u : Atlas s c}
    {d : TorusAtlas.State} {γ : ℝ → TorusAtlas.State} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite.Packet (orbit orbit_bound orbit_continuous)
variable {us : Atlas s (-4*H)} (β ρ) (w : Window us a)

def κ := (1 + 2 * |(K_bound β ρ w 0).choose|)⁻¹

theorem κ_pos : 0 < κ β ρ w := by unfold κ; positivity

theorem mean_K : orbit (fun z => eval 0 (Kfield β ρ w z)) = fun z => avg (Kfield β ρ w z) :=
  funext fun z => orbit_eval (K_turn β ρ w) 0 z

def pin (z : Labels) :=
  1 + κ β ρ w * (eval 0 (Kfield β ρ w z) - avg (Kfield β ρ w z))

theorem pin_range (z : Labels) : 0 < pin β ρ w z ∧ pin β ρ w z < 2 := by
  let B := (K_bound β ρ w 0).choose
  have h₀ := (K_bound β ρ w 0).choose_spec
  have h₁ := orbit_bound h₀ z
  rw [mean_K] at h₁
  have h₂ : |eval 0 (Kfield β ρ w z) - avg (Kfield β ρ w z)| < 1 + 2*|B| := by
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    linarith only [h₀ z,h₁,le_abs_self B]
  have h₃ : |κ β ρ w * (eval 0 (Kfield β ρ w z) - avg (Kfield β ρ w z))| < 1 := by
    rw [abs_mul,abs_of_pos (κ_pos _ _ _),κ,inv_mul_lt_iff₀ (by positivity),mul_one]
    exact h₂
  unfold pin
  constructor <;> linarith only [(abs_lt.mp h₃).1,(abs_lt.mp h₃).2]

/-- Density on the residual orbit, determined by the free TT momentum. -/
def origin : Origin where
  p := pin β ρ w
  cont := by
    have hm := orbit_continuous (K_cont β ρ w 0)
    rw [mean_K] at hm
    exact continuous_const.add (continuous_const.mul ((K_cont β ρ w 0).sub hm))
  price := 2
  bound z := (abs_of_pos (pin_range β ρ w z).1).trans_le (pin_range β ρ w z).2.le
  pos z := (pin_range β ρ w z).1.le
  norm := norm_density (K_turn β ρ w) _

theorem pin_at (z : Labels) (y : Point) :
    0 < eval y (density (κ β ρ w) (Kfield β ρ w z)) ∧
    eval y (density (κ β ρ w) (Kfield β ρ w z)) < 2 := by
  let v := fun (i : I) (t : ℝ) => AntiWick.turn (AntiWick.Infinite.component i) t
  have h := pin_range β ρ w (v 0 (y 0) (v 1 (y 1) (v 2 (y 2) z)))
  have he : (0:Point) + y 0 • axis 0 + y 1 • axis 1 + y 2 • axis 2 = y := by
    funext i
    fin_cases i <;> simp [axis]
  have ht := K_turn β ρ w
  unfold Equivariant at ht
  simp only [pin,v,ht,eval_translate,avg_translate,he] at h
  rwa [density_eval]

/-- Both readings use precisely the same origin on every orbit. -/
def atOffset (x : Point) (z : Labels) :=
  (origin β ρ w).score (fun z => eval x (Xfield β ρ w z)) z

theorem relative (x : Point) (z : Labels) :
    atOffset β ρ w x z = avg (density (κ β ρ w) (Kfield β ρ w z) *
      translate x (Xfield β ρ w z)) := by
  let f := fun y => density (κ β ρ w) (Kfield β ρ w y) * translate x (Xfield β ρ w y)
  have h : Equivariant f := by
    intro j τ y
    exact (congrArg₂ (· * ·) (centered (K_turn β ρ w) (κ β ρ w) j τ y)
      (Rod.shifted (X_turn β ρ w) x j τ y)).trans (translate_mul _ _ _).symm
  have he : (fun y => (origin β ρ w).p y * eval x (Xfield β ρ w y)) =
      fun y => eval 0 (f y) := by
    funext y
    dsimp only [f]
    rw [map_mul,density_eval,eval_translate,zero_add]
    rfl
  rw [atOffset,Origin.score,he]
  exact orbit_eval h 0 z

theorem relative_gap (z : Labels) :
    atOffset β ρ w 0 z - atOffset β ρ w halfTurn z =
      κ β ρ w * cross (Stripe.decode β ρ w z) := by
  rw [relative,relative,translate_zero,← map_sub,← mul_sub,Kfield_eq,Xfield_eq]
  let y := Stripe.decode β ρ w z
  have hz : avg (gap (pos y)) = 0 := by rw [gap,map_sub,avg_translate,sub_self]
  change avg (density (κ β ρ w) (mom y) * gap (pos y)) = κ β ρ w * cross y
  rw [density,add_mul,one_mul,smul_mul_assoc,sub_mul,smul_mul_assoc,one_mul,
    map_add,map_smul,map_sub,map_smul,hz,smul_zero,sub_zero,zero_add]
  rfl

#print axioms origin
#print axioms pin_at
#print axioms relative
#print axioms relative_gap
end ADM.Slice.Rod.StripeClock
