import SliceHorizonSignal

/-! # Resource bounds for a late-time gravitational readout -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z ε e : ℝ}
variable {V : R} {w v : Word} {a : ℝ} {n : ℕ}

/-- A single setting and readout distinguish the two hypotheses on all
    normalized inputs. The two hypothesized fields can be different. -/
def Reliable (hc : 0 < hubble c) (k : Spacelike V) (s : Menu c)
    (t u : ℝ) (w v : Word) (a : ℝ) : Prop :=
  (∀ x : Space, ‖x‖ = 1 → ‖output (clockPair hc k t s) w v a true x‖^2 = 1) ∧
  (∀ x : Space, ‖x‖ = 1 → ‖output (clockPair hc k (t+u) s) w v a true x‖^2 = 0)

theorem reliable_iff (hc : 0 < hubble c) (k : Spacelike V) (s : Menu c) (t u : ℝ)
    (h : Closed w v) (a : ℝ) :
    Reliable hc k s t u w v a ↔
    plus w v a (signal c t s) = 1 ∧ plus w v a (signal c (t+u) s) = 0 := by
  constructor
  · intro hq
    have hs := hq.1 _ ground_norm
    have ht := hq.2 _ ground_norm
    simpa only [h.law,↓reduceIte,ground_norm,one_pow,mul_one] using And.intro hs ht
  intro he
  constructor <;> intro x hx <;> simp only [h.law,↓reduceIte,hx,one_pow,mul_one,he.1,he.2]

theorem Reliable.lower {hc : 0 < hubble c} {k : Spacelike V} {s : Menu c}
    (h : Reliable hc k s t u w v a) (hu : 0 < u) (hp : Closed w v)
    (ha : w.length ≤ n) (hb : v.length ≤ n) :
    4*π*size c t ≤ n^2 * lag c u ∧
    (Reversible w v n → 8*π*size c t ≤ n^2 * lag c u) ∧
    ∀ {r : ℝ}, w.confined r → v.confined r → π * size c t ≤ n * r * lag c u := by
  obtain ⟨hl,hr⟩ := (reliable_iff hc k s t u hp a).mp h
  have hs := signal_close hc t hu s
  have he := required w v hl hr (B:=(n:ℝ)^2/4) (by linarith only [hp.square ha hb])
  refine ⟨?_,?_,?_⟩
  · rw [← le_div_iff₀ (size_pos c t),mul_div_assoc]
    linarith only [he,mul_le_mul_of_nonneg_left hs (sq_nonneg (n:ℝ))]
  · intro hg
    rw [← le_div_iff₀ (size_pos c t),mul_div_assoc]
    exact (hg.budget hl hr).trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  intro r hw hv
  have h₀ := (abs_nonneg _).trans (Word.stays hw).1
  rw [← le_div_iff₀ (size_pos c t),mul_div_assoc]
  exact (hp.box_budget hw hv ha hb hl hr).trans (mul_le_mul_of_nonneg_left hs (by positivity))
#print axioms reliable_iff
#print axioms Reliable.lower

end ADM.Slice.GraphFlux.ProperNormal.Horizon
