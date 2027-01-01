import TorusBoundaryNonreturn
import TorusBoundaryFinite
import TorusUniversalClock

/-! # One physical clock for a complete chart interval -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

open AntiWick.Infinite (neutral)
open TorusTomography (Active Probe Resolves table decode)
variable {i j k : Site} {σ : ℝ}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

theorem active (hs : Signed u a i j k σ) :
    Active (continuum b ρ hs.window) (Icc (s-a) (s+a)) := by
  intro t ht
  have h : |t-s| ≤ a := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨p,q,_,_,hp,hq,ho,hne⟩ := Universal.transition b ρ hs.window hs.curved 0 h
  exact ⟨p,q,hp,hq,ho,hne⟩

theorem middle (s : ℝ) (ha : 0 < a) : s ∈ Icc (s-a) (s+a) :=
  ⟨sub_le_self _ ha.le,le_add_of_nonneg_right ha.le⟩

/-- Both the preparations and detector vectors are finite linear combinations
of exactly neutral occupations. The same family works on the whole interval. -/
def Resolution (ha : Window u a) (P : Finset (Probe particles)) (δ : ℝ) : Prop :=
  let A := continuum b ρ ha
  let κ := rate b c
  let J := Icc (s-a) (s+a)
  Resolves A κ s J P δ ∧
  (∀ t ∈ J, decode A κ s (s-a) (s+a) P δ (table A κ s P t) = t) ∧
  (∀ᶠ S in atTop, Resolves (cylinder b ρ ha S) κ s J P (δ/2)) ∧
  (∀ t ∈ J, ∀ v : ↥P → ℝ, ∀ (B : TorusUnitary.Path ↥neutral) (ε : ℝ),
    (∀ r ∈ J, ‖B.H r - A.H r‖ ≤ ε) →
    |decode A κ s (s-a) (s+a) P δ v - t| ≤
      (‖v - table B κ s P t‖ + 2 * (|κ| * ε * |t-s|)) / δ)

theorem resolution (hs : Signed u a i j k σ) :
    ∃ P : Finset (Probe particles), ∃ δ > 0, Resolution b ρ hs.window P δ := by
  have hk := rate_ne b u.branch
  have hm := middle s hs.window.pos
  obtain ⟨P,δ,hd,hP,hS⟩ := TorusTomography.global_cutoffs
    (continuum b ρ hs.window) (rate b c) s particles_dense hm hk (active b ρ hs)
    (no_return b ρ hs hk) (L:=atTop) (cylinder b ρ hs.window) (by
      intro ε he
      filter_upwards [energy_limit hs.window ε he] with S hS v _
      exact hS b ρ v)
  exact ⟨P,δ,hd,hP,fun t ht => hP.decode_exact hd ht,hS,
    fun t ht v B _ he => hP.decode_perturbed hm hd ht v B he⟩

/-- The radius is independent of the positive Planck scale and all mode widths.
The finite probe family and conditioning constant may depend on these. -/
theorem full_interval (u : Atlas s c) :
    ∃ a > 0, ∃ ha : Window u a, ∀ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width),
      ∃ P : Finset (Probe particles), ∃ δ > 0, Resolution b ρ ha P δ := by
  obtain ⟨a,i,j,k,σ,hs⟩ := signed_exists u
  exact ⟨a,hs.window.pos,hs.window,fun b ρ => resolution b ρ hs⟩

#print axioms active
#print axioms resolution
#print axioms full_interval

end ADM.Quantum.TorusAtlas.Clip.Boundary
