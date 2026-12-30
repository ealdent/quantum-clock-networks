import NormalReadings

/-! # Recovering a symmetric spatial-gradient observable from the traced Einstein force -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
open Erase
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def focus (a : L) : Integrated := ofLabel (a - 2*Conformal.curvature)

def traceCombination (K V : Op D) := (-2:ℂ) • move (move K V) K + (3/2:ℂ) • K

/-- Only six input readings, a traced force and three successive symbol
operations. Values of M at non-probes are arbitrary and never tested. -/
structure ForceData (ρ : Positions D) (K : Op D) (M : L → Op D) (a : L) : Prop where
  remainder : Conformal.NoGrad a
  positions : ∀ p, Probe p → ρ.acts (ofLabel p) (M p)
  force : ρ.acts (focus a) (traceCombination K (M metric.v))
  responds : ∀ p, Probe p → ∀ n x, n < 3 → Reach (focus a) n x →
    ρ.differentiates K (M p) p x

variable {ρ : Positions D} {K : Op D} {M : L → Op D} {a : L} {j : D →ₗ[ℂ] E}

theorem trace_symmetry (k : Sym j K) {V : Op D} (v : Sym j V) :
    Sym j (traceCombination K V) :=
  (((k.move v).move k).scale _ (by simp only [map_neg,map_ofNat])).add
    (k.scale _ (by simp only [map_div₀,map_ofNat]))

theorem ForceData.generate (d : ForceData ρ K M a)
    (k : Sym j K) (m : ∀ p, Probe p → Sym j (M p))
    {n : ℕ} {x : Integrated} (r : Reach (focus a) n x) (bound : n ≤ 3) :
    ρ.existsSym j x := by
  induction r with
  | base => exact ⟨_,d.force,trace_symmetry k (m _ .volume)⟩
  | lift _ h => exact h (by omega)
  | add _ _ h g => exact (h bound).add (g bound)
  | scale c _ h => exact (h bound).scale c
  | vary hp hx h =>
    exact (h (by omega)).vary k (m _ hp) (d.responds _ hp _ _ bound hx)

theorem ForceData.gradient (d : ForceData ρ K M a)
    (k : Sym j K) (m : ∀ p, Probe p → Sym j (M p)) :
    ∃ F, ρ.acts (ofLabel (gradientTest halfDensity)) F ∧ Sym j F :=
  d.generate k m (Reach.gradient d.remainder) le_rfl
#print axioms trace_symmetry
#print axioms ForceData.generate
#print axioms ForceData.gradient
end ADM.Quantum.NormalField
