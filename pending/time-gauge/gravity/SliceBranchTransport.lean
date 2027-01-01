import SliceBranchObstruction
import SliceMultiTransportEvent
import SliceRecover

/-! # Two distinct vacuum metrics with the same quantum evolution -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Branch
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (End neutral)
open Quantum.Motion
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (UniformZero packetState)
variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ η δ D t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
open Sample.Binary (weights site)
variable {h : ℝ} {n : ℕ} (b : Gauge u) (ρ : TorusQuantum.Width)
open Dressed
open Quantum.Sharp.Free (path U_eq_packet)
open Quantum.TorusUnitary (Path)
open Multi (vacuum chart)
attribute [local instance] Quantum.TorusUnitary.Path.realE
variable (β : ScaleTT.Frame) (w : Window u a) (S : Finset X) (x : X)
def Exact (F : Bool → Frame) (P : End) (h : ℝ) (A : Path ↥neutral) (x : X) : Prop :=
  ∀ {S : Finset X} {N M : X → ℝ} {B C : X → X}
    (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C),
  let J := Multi.Transport.gen F false (weights P) h A (event x) hn hb
  let K := Multi.Transport.gen F false (weights P) h A (event x) hm hc
  J*K-K*J = Multi.Transport.raised F false (weights P) h A (event x) hn hb hm hc

theorem exact_iff (F : Bool → Frame) (P : End) (h : ℝ) (A : Path ↥neutral) :
    Exact F P h A x ↔ Closes F P h := by
  constructor
  · intro he U N M B C hn hb hm hc
    exact (Multi.Transport.bracket_iff _ _ _ _ A (event x) _ _ _ _).mp (he hn hb hm hc)
  intro he U N M B C hn hb hm hc
  exact (Multi.Transport.bracket_iff _ _ _ _ A (event x) _ _ _ _).mpr (he hn hb hm hc)

theorem difference (hs : Distinct.Separated q₁ q₂) (hh : 0 < h) (hn : 0 < n) :
    let F := vacuum q₁ q₂ b
    let A := path β ρ w h
    let P := Sharp.projection a ρ j p₁ p₂ h
    let E := Vote.effect (meter a ρ j p₁ p₂ h) n
    Exact F P h A x ∧ Commute P E ∧ ¬ Exact F E h A x ∧ 3/16 ≤ ‖E-E^2‖ := by
  obtain ⟨hi,he,hn',hb,_⟩ := obstruction q₁ q₂ b ρ w hs hh hn
  dsimp only
  rw [exact_iff,exact_iff]
  exact ⟨hi,he,hn',hb⟩

abbrev sections (h : ℝ) :=
  space (path β ρ w h) h (event x) (chart (vacuum q₁ q₂ b) false) S

def valid {h : ℝ} (Ψ : ↥(sections q₁ q₂ b ρ β w S x h)) : Prop :=
  Multi.Transport.Solves (vacuum q₁ q₂ b) false
    (weights (Sharp.projection a ρ j p₁ p₂ h)) h (path β ρ w h) (event x) Ψ

theorem valid_iff (hh : 0 < h) (Ψ : ↥(sections q₁ q₂ b ρ β w S x h)) :
    valid q₁ q₂ b ρ β w S x Ψ ↔ Dressed.Solves Ψ :=
  Multi.Transport.kernel _ _ _ _ _ _ hh.ne'
    (Multi.Transport.binary (Sharp.is_projection _ _ _ _ _ _).isIdempotentElem)
    (Multi.Transport.complete _) Ψ
/-- Existence of actual transported representatives and equality on the marked component. -/
theorem propagate_all (hh : 0 < h) (ψ : ℝ → ↥neutral) :
    let R := sections q₁ q₂ b ρ β w S x h
    (∃ Ψ : ↥R, valid q₁ q₂ b ρ β w S x Ψ ∧ Ψ.val (horizontal 0) = ψ h) ∧
    (∀ Ψ : ↥R, valid q₁ q₂ b ρ β w S x Ψ → Ψ.val (horizontal 0) = ψ h →
      ∀ t, |t| ≤ min T₁ T₂ → Ψ.val (horizontal t) = packetState β ρ w ψ h t) := by
  dsimp only
  constructor
  · obtain ⟨Ψ,hs,he⟩ := Dressed.onto (path β ρ w h) h (event x)
      (chart (vacuum q₁ q₂ b) false) S (horizontal 0) (ψ h)
    exact ⟨Ψ,(valid_iff q₁ q₂ b ρ β w S x hh Ψ).mpr hs,he⟩
  intro Ψ hs he t ht
  have h₀ : |(0:ℝ)| ≤ min T₁ T₂ := by
    rw [abs_zero]
    exact (lt_min q₁.duration q₂.duration).le
  have hd : Dressed.Solves Ψ := (valid_iff q₁ q₂ b ρ β w S x hh Ψ).mp @hs
  rw [hd.transport hh.ne' (Multi.horizontal_connected q₁ q₂ b false h₀ ht S),he]
  exact U_eq_packet β ρ w hh ψ t

theorem equation (hh : 0 < h) {Ψ : ↥(sections q₁ q₂ b ρ β w S x h)}
    (hs : valid q₁ q₂ b ρ β w S x Ψ) (ht : |t| ≤ min T₁ T₂) :
    HasDerivAt (fun r => Ψ.val (horizontal r))
      ((path β ρ w h).generator h⁻¹ t (Ψ.val (horizontal t))) t := by
  have hd : Dressed.Solves Ψ := (valid_iff q₁ q₂ b ρ β w S x hh Ψ).mp @hs
  have he : HasDerivAt (fun r => event x (horizontal r)) 1 t := hasDerivAt_id' _
  simpa only [one_smul] using hd.derivative hh.ne' (Einstein.horizontal_plot S t)
    (Multi.horizontal_good q₁ q₂ b false ht S) he

#print axioms exact_iff
#print axioms difference
#print axioms valid_iff
#print axioms propagate_all
#print axioms equation

end Branch

end ADM.Slice
