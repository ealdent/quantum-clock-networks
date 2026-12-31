import TorusCanonicalStationaryWord
import TorusCanonicalStationaryNorm
import TorusCanonicalStationaryEffects

/-! # One stationary experiment for a finite menu of ordered tests -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (End neutral)
open Pair.Sample (signal)
open Sequence (origin)

set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c ε δ : ℝ} {u : Atlas s c} {A : Finset Site}
  {K : Set ↥neutral} {n m : ℕ} {P Q : instruments}

variable (ρ : TorusQuantum.Width) (w : Window u a)

/-- The apparatus parameters are chosen once for the entire finite menu.
Both the menu choice and every reading can then be arbitrary. -/
theorem menu {ι : Type} [Finite ι] (L : ι → List instruments)
    (hp : ∀ i, ∀ P ∈ L i, Supported A P.val) (hb : ∀ i, ∀ P ∈ L i, ‖P.val‖ ≤ 1)
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ i, ∀ x ∈ K, ∀ τ : ℕ → Reading a,
      ‖word (actual ρ w β h n m) (L i) τ (dial s c A 0 x) -
        dial s c A 0 (word (free s c) (L i) τ x)‖ < ε := by
  filter_upwards [eventually_all.mpr fun i => ordered ρ w (L i) (hp i) (hb i) hK he] with n hn
  filter_upwards [eventually_all.mpr hn] with m hm
  filter_upwards [eventually_all.mpr hm] with h hh β hβ i
  exact hh i β hβ

/-- Complex transition amplitudes converge uniformly even when the
test bra is chosen after the dynamics, anywhere in the unit ball. -/
theorem transitions {ι : Type} [Finite ι] (L : ι → List instruments)
    (hp : ∀ i, ∀ P ∈ L i, Supported A P.val) (hb : ∀ i, ∀ P ∈ L i, ‖P.val‖ ≤ 1)
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ i, ∀ x ∈ K, ∀ τ : ℕ → Reading a,
      ∀ y : ↥neutral, ‖y‖ ≤ 1 →
      ‖⟪dial s c A 0 y,word (actual ρ w β h n m) (L i) τ (dial s c A 0 x)⟫_ℂ -
        ⟪y,word (free s c) (L i) τ x⟫_ℂ‖ < ε := by
  filter_upwards [menu ρ w L hp hb hK he] with n hn
  filter_upwards [hn] with m hm
  filter_upwards [hm] with h hh β hβ i x hx τ y hy
  rw [← (dial s c A 0).inner_map_map y,← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans_lt ((mul_le_of_le_one_left
    (norm_nonneg _) ((dial s c A 0).norm_map y |>.trans_le hy)).trans_lt (hh β hβ i x hx τ))

def bracket (X Y : End) : End := X * Y - Y * X

theorem commutator (hp : Supported A P.val) (hq : Supported A Q.val)
    (hb : ‖P.val‖ ≤ 1) (hd : ‖Q.val‖ ≤ 1) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K, ∀ r t : Reading a,
      ‖bracket (actual ρ w β h n m P r) (actual ρ w β h n m Q t) (dial s c A 0 x) -
        dial s c A 0 (bracket (free s c P r) (free s c Q t) x)‖ < ε := by
  filter_upwards [two ρ w hp hq hb hd hK (half_pos he),
    two ρ w hq hp hd hb hK (half_pos he)] with n hn hn'
  filter_upwards [hn,hn'] with m hm hm'
  filter_upwards [hm,hm'] with h hh hh' β hβ x hx r t
  rw [bracket,bracket,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    map_sub,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans_lt
    ((add_lt_add (hh β hβ x hx r t) (hh' β hβ x hx t r)).trans_eq (add_halves _))

theorem noncommuting (hp : Supported A P.val) (hq : Supported A Q.val)
    (hb : ‖P.val‖ ≤ 1) (hd : ‖Q.val‖ ≤ 1) {r t : Reading a}
    (ht : ¬ Commute (free s c P r) (free s c Q t)) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ β : ScaleTT.Frame, Pair.Matched s β →
        ¬ Commute (actual ρ w β h n m P r) (actual ρ w β h n m Q t) := by
  obtain ⟨x,hx⟩ : ∃ x, bracket (free s c P r) (free s c Q t) x ≠ 0 := by
    by_contra! hz
    apply ht
    change free s c P r * free s c Q t = free s c Q t * free s c P r
    apply ContinuousLinearMap.ext
    intro y
    have hy := hz y
    rw [bracket,ContinuousLinearMap.sub_apply,sub_eq_zero] at hy
    exact hy
  filter_upwards [commutator ρ w hp hq hb hd (isCompact_singleton (x:=x))
    (norm_pos_iff.mpr hx)] with n hn
  filter_upwards [hn] with m hm
  filter_upwards [hm] with h hh β hβ hc
  have hdif := hh β hβ x (Set.mem_singleton x) r t
  rw [bracket,hc.eq,sub_self,ContinuousLinearMap.zero_apply,zero_sub,norm_neg,
    LinearIsometryEquiv.norm_map] at hdif
  exact (lt_irrefl _ hdif)

#print axioms menu
#print axioms transitions
#print axioms noncommuting
#print axioms commutator
end ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
