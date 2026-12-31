import TorusShearUniformOrientation

/-! # A finite parity experiment with a hidden gravitational kick -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
open Readout (pointer)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

variable {s c a T ε p h t d δ : ℝ} {u : Atlas s c} {j : Fin 5}
  {Γ : ℝ → ℝ → TorusAtlas.State} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {E : Fock.Lift.Scheme} {J : Reserve E} {R : ℕ} {w : Window u a}
  {K : Set Fock.Space} {M : ℕ → Marks}

namespace Counter
open Synthesis
open Regraph (Datum Mark Valid period)
variable {U : Datum} {b v : ℝ}

/-- One sufficient integer sample size for maximum error e. -/
def shots (η e : ℝ) : ℕ := ⌈128*Real.log (4/e) / η^2⌉₊ + 1

theorem shots_bound {η : ℝ} (hη : 0 < η) (e : ℝ) :
    Real.log (4/e) ≤ 2*(shots η e:ℝ)*(η/16)^2 := by
  have h₀ : 128*Real.log (4/e) / η^2 ≤ (shots η e:ℝ) := by
    unfold shots
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have h := (div_le_iff₀ (sq_pos_of_pos hη)).mp h₀
  linarith only [h]

/-- The scale, graph and optics may all be fixed before the kick is selected.
The schedule depends on the desired time resolution, not on the unknown
magnitude, orientation, readout time, mixture weight or confidence level. -/
theorem hidden_clock (s : ℝ) {c : ℝ} (hc : c ≠ 0) (j : Fin 5) :
    ∃ (u : Atlas s c) (a : ℝ) (w : Window u a), WaveBounds u a ∧
    ∃ (M : ℕ → Marks), Tendsto M atTop atTop ∧
    ∃ d ε Γ, 0 < d ∧ ∀ b ∈ Ioo (0:ℝ) d,
    ∃ T v, 0 < T ∧ Band u a j b d T ε v Γ ∧
    ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (R : ℕ)
      {U : Datum} (g : Valid U) (m : Mark), ∃ S : ℝ → Settings,
    ∀ τ ∈ Ioc (0:ℝ) T, ∀ h ∈ Ioo (0:ℝ) (S τ).limit,
      let D := sensor Fock.six R M w β ρ j g m (S τ).n (S τ).k (S τ).L h
      let X := fun p => blank R a ρ j p h
      Calibrated u a j Γ b d T (v*τ/64) D X ∧
      ∀ p, b ≤ |p| → |p| ≤ d → ∀ t, τ ≤ |t| → |t| ≤ T →
        Recoil (D t) j (X p) (rise u a j p*|t|) ∧
        ∀ e > (0:ℝ), ∀ z ∈ Icc (0:ℝ) 1,
          Reliable (v*τ) e (coherent (D t) j (X p)) (mixture (D t) j (X p) z)
            (shots (v*τ) e) := by
  obtain ⟨u⟩ := TorusAtlas.atlas_exists s hc
  obtain ⟨a,w,hb⟩ := valid_window u
  obtain ⟨M,hm⟩ := exists_seq_tendsto (atTop : Filter Marks)
  obtain ⟨d,T,ε,Γ,f⟩ := fan w j
  refine ⟨u,a,w,hb,M,hm,d,ε,Γ,f.radius,?_⟩
  intro b hb'
  obtain ⟨T',v,r⟩ := f.band hb'.1 hb'.2
  refine ⟨T',v,(r.rays 0 (by simpa using f.radius.le)).duration,r,?_⟩
  intro β ρ R U g m
  obtain ⟨S,hS⟩ := r.schedule w hb β ρ Fock.six R hm g m
    (isCompact_singleton (x:=Fock.embed Fock.ground))
  refine ⟨fun τ => S (v*τ/64),?_⟩
  intro τ hτ h hh
  have hv := mul_pos r.speed hτ.1
  have q := hS (v*τ/64) (by positivity) h hh.1 hh.2 _ (mem_singleton _) Fock.ground_norm
  refine ⟨q,?_⟩
  intro p hl hp t ht₀ ht
  refine ⟨q.recoil w r hl hp
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht₀ r.speed.le) (by norm_num)) ht,?_⟩
  intro e he
  exact (q.samples w r hτ.1 le_rfl he (Nat.succ_pos _) (shots_bound hv e) hl hp ht₀ ht).2

#print axioms shots_bound
#print axioms hidden_clock
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
