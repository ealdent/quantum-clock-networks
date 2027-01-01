import TorusCanonicalMeasurement

/-! # Uniform limits of ordered radiation experiments -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

namespace Measurement
variable {T : Type} [TopologicalSpace T] [CompactSpace T] {B : T → Device}
  (M : Measurement s c a)

/-- Operations act from the right. Choices of times and detectors may
repeat and are entirely independent. -/
def reported (h : ℝ) (β : ScaleTT.Frame) (B : T → Device)
    (L : List (Reading a × T)) : End :=
  (L.map (fun v => M.sample h β v.1 (B v.2))).prod

def predicted (s c : ℝ) (B : T → Device) (L : List (Reading a × T)) : Device :=
  (L.map (fun v => radiation s c v.1 (B v.2))).prod

/-- All intermediate states of words of bounded length fit one compact set. -/
theorem reachable (s c a : ℝ) (hb : ∀ i, ‖B i‖ ≤ C)
    (hc : ∀ x, Continuous (fun i => B i x)) (hK : IsCompact K) (n : ℕ) :
    ∃ K' : Set Fock.Space, IsCompact K' ∧ ∀ x ∈ K,
      ∀ L : List (Reading a × T), L.length ≤ n → predicted s c B L x ∈ K' := by
  induction n with
  | zero =>
    refine ⟨K,hK,fun x hx L hl => ?_⟩
    have he : L = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst L
    exact hx
  | succ n ih =>
    obtain ⟨Z,hZ,hz⟩ := ih
    obtain ⟨Y,hY,hy⟩ := radiation_image_compact s c a hb hc hZ
    refine ⟨K ∪ Y,hK.union hY,fun x hx L hl => ?_⟩
    cases L with
    | nil => exact Or.inl hx
    | cons v L =>
      exact Or.inr (hy _ (hz x hx L (Nat.le_of_succ_le_succ hl)) _ v.1.property v.2)

theorem words (hb : ∀ i, ‖B i‖ ≤ C)
    (hc : ∀ x, Continuous (fun i => B i x)) (hK : IsCompact K) (he : 0 < ε) (n : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ L : List (Reading a × T), L.length ≤ n →
      ‖M.reported h β B L (M.prepare h x) -
        M.prepare h (predicted s c B L x)‖ < ε := by
  induction n generalizing ε with
  | zero =>
    refine Eventually.of_forall (fun h β hm x hx L hl => ?_)
    have h0 : L = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst L
    simpa [reported,predicted] using he
  | succ n ih =>
    let η := ε/(|C|+1)
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨Z,hZ,hz⟩ := reachable s c a hb hc hK n
    filter_upwards [M.controlled,ih hη,M.limit hb hc hZ hη] with h hh ht ho β hm x hx L hl
    cases L with
    | nil => simpa [reported,predicted] using he
    | cons v L =>
      have hL := Nat.le_of_succ_le_succ (show L.length.succ ≤ n.succ from hl)
      let P := M.sample h β v.1 (B v.2)
      let y := predicted s c B L x
      have hp : ‖P‖ ≤ |C| := (hh β v.1 _).1.trans ((hb v.2).trans (le_abs_self C))
      have hy := ho β hm y (hz x hx L hL) v.1 v.2
      refine (norm_sub_le_norm_sub_add_norm_sub _ (P (M.prepare h y)) _).trans_lt
        ((add_lt_add_of_le_of_lt ?_ hy).trans_eq (show |C| * η+η = ε from ?_))
      · change ‖P (M.reported h β B L (M.prepare h x)) - P (M.prepare h y)‖ ≤ _
        rw [← map_sub]
        exact (P.le_opNorm _).trans
          (mul_le_mul hp (ht β hm x hx L hL).le (norm_nonneg _) (abs_nonneg _))
      rw [← add_one_mul]
      exact mul_div_cancel₀ ε (by positivity : |C| + 1 ≠ 0)

#print axioms reachable
#print axioms words

end Measurement

end ADM.Quantum.Osgood.Quadratic.Canonical
