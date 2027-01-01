import TorusCanonicalStationaryBase

/-! # Uniform nonlinear comparison at one or two arbitrary readings -/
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

theorem one (hp : Supported A P.val) (hb : ‖P.val‖ ≤ 1)
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K, ∀ t : Reading a,
      ‖actual ρ w β h n m P t (dial s c A 0 x) - dial s c A 0 (free s c P t x)‖ < ε := by
  have hd := hK.image (dial s c A 0).continuous
  filter_upwards [Control.actual ρ w (F:=installed s c P)
    (fun t => install_support s c t hp) (fun t => (install_norm s c t P).trans_le hb)
    (fun x => (install_continuous s u.branch P x).comp continuous_subtype_val) hd he] with n hn
  filter_upwards [hn] with m hm
  filter_upwards [hm] with h hh β hβ x hx t
  have h₁ := hh β hβ _ ⟨x,hx,rfl⟩ t
  rw [exact_step w hp t x] at h₁
  exact h₁

/-- All possible freely evolved outputs of an instrument on a compact family. -/
def outputs (s c a : ℝ) (P : instruments) (K : Set ↥neutral) : Set ↥neutral :=
  (fun z : Reading a × ↥neutral => free s c P z.1 z.2) '' (univ ×ˢ K)

theorem compact_outputs (s c a : ℝ) (P : instruments) (hK : IsCompact K) :
    IsCompact (outputs s c a P K) := by
  letI := Sequence.compact_reading a
  exact (isCompact_univ.prod hK).image (free_joint s c P)

theorem output_mem (s c : ℝ) (P : instruments) (t : Reading a) {x : ↥neutral}
    (hx : x ∈ K) : free s c P t x ∈ outputs s c a P K :=
  ⟨(t,x),⟨Set.mem_univ _,hx⟩,rfl⟩

theorem step {T : End} {x y z : ↥neutral} (hc : ‖T‖ ≤ 1)
    (hxy : ‖x-y‖ < ε/2) (hyz : ‖T y-z‖ < ε/2) : ‖T x-z‖ < ε := by
  have ht : ‖T x - T y‖ < ε / 2 := by
    rw [← map_sub]
    exact ((T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hc)).trans_lt hxy
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add ht hyz).trans_eq (add_halves _))

theorem two (hp : Supported A P.val) (hq : Supported A Q.val)
    (hb : ‖P.val‖ ≤ 1) (hd : ‖Q.val‖ ≤ 1) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K, ∀ r t : Reading a,
      ‖(actual ρ w β h n m P r * actual ρ w β h n m Q t) (dial s c A 0 x) -
        dial s c A 0 ((free s c P r * free s c Q t) x)‖ < ε := by
  filter_upwards [one ρ w hq hd hK (half_pos he),
    one ρ w hp hb (compact_outputs s c a Q hK) (half_pos he)] with n hn hn'
  filter_upwards [hn,hn',Pointer.far A] with m hm hm' hs
  filter_upwards [hm,hm'] with h hh hh' β hβ x hx r t
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  exact step (T:=actual ρ w β h n m P r) (actual_norm ρ w hp hb hs.1 n β h r) (hh β hβ x hx t)
    (hh' β hβ _ (output_mem s c Q t hx) r)

#print axioms one
#print axioms two
end ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
