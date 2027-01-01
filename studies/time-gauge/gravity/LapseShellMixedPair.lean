import LapseShellMatch
import LapseShellMixed

/-! # Mixed weak kinetic laws for just two real lapses -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Quantum Quantum.LocalHessian
open Quantum.LatticeTT (mean_product d_sine d_cosine phase_quarter)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
namespace Torus
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {u : Study R (State μ F)} {v : Ω → Volume} {m : Ω → Flux}

namespace Face
variable {d : ℕ} {f : Face d}


/-- Only the symmetry matrix elements actually used in the two tests. -/
def Sym (u : Study R (State μ F)) : Prop :=
  ∀ N, line.pulses.pulse N → ∀ p (y : u.D),
    realPair (u.F p u.ψ.val) (u.H N y) = realPair (u.hit N p) y.val ∧
    realPair (u.H N u.ψ) (u.F p y.val) = realPair (u.base N p) y.val

theorem sandwich (hs : Sym u) {N : R} (hn : line.pulses.pulse N) (p : R) (y : u.D) :
    u.mixed N p y = -2 * realPair (u.velocity N p) y.val := by
  obtain ⟨h₁,h₂⟩ := hs N hn p y
  unfold Study.mixed
  rw [flip y.val,flip (u.F p y.val),h₁,h₂]
  simp only [Study.velocity,realPair,inner_sub_left,Complex.sub_re]
  ring

/-- The two mixed double commutators agree on identical local products. -/
def Matches (u : Study R (State μ F)) (T : Set u.D) : Prop :=
  ∀ p q, M₀*p = L₀*q → ∀ y ∈ T, u.mixed M₀ p y = u.mixed L₀ q y

/-- The test vectors are complex total. Reality is required only on their
pairings with the velocity differences along coinciding products. -/
structure RealCyclic (u : Study R (State μ F)) (T : Set u.D) : Prop where
  total : Dense (Submodule.span ℂ (Subtype.val '' T) : Set (State μ F))
  real : ∀ p q, M₀*p = L₀*q → ∀ y ∈ T, (⟪u.velocity M₀ p - u.velocity L₀ q,y.val⟫_ℂ).im = 0

theorem coincidence {T : Set u.D} (hs : Sym u) (ht : RealCyclic u T)
    (hm : Matches u T) : Coincide u := by
  intro p q h
  let z := u.velocity M₀ p - u.velocity L₀ q
  have hT : ∀ y ∈ Submodule.span ℂ (Subtype.val '' T), ⟪z,y⟫_ℂ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨v,hv,rfl⟩
      refine Complex.ext ?_ (ht.real p q h v hv)
      have he := hm _ _ h v hv
      rw [sandwich hs (N:=M₀) (.inr ⟨0,rfl⟩),sandwich hs (N:=L₀) (.inl rfl)] at he
      simp only [z,inner_sub_left,Complex.sub_re,Complex.zero_re,sub_eq_zero]
      exact mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) he
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right,hx,hy,zero_add]
    | smul a y _ h => rw [inner_smul_right,h,mul_zero]
  have hz : z ∈ {w : State μ F | ⟪z,w⟫_ℂ = 0} :=
    closure_minimal (fun y hy => hT y hy)
      (isClosed_eq (Continuous.inner continuous_const continuous_id) continuous_const)
      (ht.total z)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

/-- Diagonal DeWitt contact represented by the real double commutator. -/
def Diagonal (u : Study R (State μ F)) (v : Ω → Volume) (κ : ℝ) : Prop :=
  ∀ p, u.mixed L₀ p ⟨u.F p u.ψ.val,u.keeps p⟩ =
    (3/4:ℝ) * κ * (∫ z, (v z).A (L₀*(p*p)) * ρ u.ψ.val z ∂μ)

theorem Diagonal.law {κ : ℝ} (d : Diagonal u v κ) (hs : Sym u) :
    Probe.Law line u v κ := by
  intro p
  have h := d p
  rw [sandwich hs (N:=L₀) (.inl rfl)] at h
  change realPair (u.velocity L₀ p) (u.F p u.ψ.val) = _
  have he : -2 * realPair (u.velocity L₀ p) (u.F p u.ψ.val) =
    (3/4:ℝ) * κ * (∫ z, (v z).A (L₀*(p*p)) * ρ u.ψ.val z ∂μ) := h
  unfold L₀ at he ⊢
  linarith only [he]

theorem pair_real {κ β : ℝ} {B : Ω → Volume} {T : Set u.D} (hx : u.ψ.val ≠ 0)
    (h : Probe line u v) (ha : ∀ z, 0 < (v z).A L₀)
    (hv : Integrable (fun z => (v z).bound ^ 2 * ρ u.ψ.val z) μ) (hd : Backward u v)
    (hc : ∀ z, Column (m z) (B z))
    (hb : Integrable (fun z => (B z).bound ^ 2 * ρ u.ψ.val z) μ)
    (hκ : κ ≠ 0) (hs : Sym u) (h₁ : Diagonal u v κ)
    (ht : RealCyclic u T) (h₂ : Matches u T)
    (hh : line.Bracket u v m β) : False :=
  exact_pair hx h ha hv hd hc hb hκ (h₁.law hs) (coincidence hs ht h₂) hh

end Face
end Torus
#print axioms Torus.Face.coincidence
#print axioms Torus.Face.pair_real
end ADM.LapseShell
