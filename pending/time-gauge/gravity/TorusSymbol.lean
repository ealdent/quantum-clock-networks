import TorusSymbolPacket

/-! # The neutral norm quantization fails to identify all symbols agreeing on the vacuum chart -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.SymbolTest
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open TorusAtlas (Coord Atlas Ball State)
open LatticeAtlas (envelope coefficient)
open Charge (wave axis_le_wave)
open Cost (weight_sum envelope_pair)
open Chart (canonical)
variable {s c t : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def Vanishes (u : Atlas s c) (f : Labels → ℝ) : Prop :=
  ∀ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (d : TorusAtlas.State),
    Ball s u.t d → LatticeExact.Vacuum c (u.z d) (u.W d) → f (canonical b ρ d.2.1 d.2.2) = 0

theorem obstruction (u : Atlas s c) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : I) :
    Vanishes u (test u.t j) ∧ 0 < size (test u.t j) ∧
    Tendsto (fun h => ‖meter u.t j h‖) (𝓝[>] (0:ℝ)) (𝓝 (size (test u.t j))) := by
  refine ⟨fun v w _ hd hv => vacuum_zero v w hd hv j,?_,
    norm_limit _ (test_continuous u.t j) (test_bound u.t j) (test_invariant u.t j)⟩
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,h⟩ := (hpos.and ((point_near s j).eventually u.near)).exists
  have hx : test u.t j (wing b ρ j r) = -(r^2) :=
    (test_on_chart b ρ h j).trans (congrArg Neg.neg (charge_at h))
  have hb : BddAbove (Set.range fun z => |test u.t j z|) :=
    ⟨_,by rintro _ ⟨z,rfl⟩; exact test_bound _ _ _⟩
  exact lt_of_lt_of_le (show 0 < |test u.t j (wing b ρ j r)| by
    rw [hx,abs_neg,abs_of_nonneg (sq_nonneg _)]
    exact sq_pos_of_pos hr) (le_ciSup hb _)

theorem no_factorization (u : Atlas s c) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ¬ ∀ (f : Labels → ℝ) (hf : Continuous f) (C : ℝ)
      (hb : ∀ z, |f z| ≤ C) (hi : ∀ j : I, Invariant (component j) f),
      Vanishes u f → Tendsto (fun h => ‖observable f hf.measurable hb hi h‖)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
  intro claim
  obtain ⟨hv,hs,ht⟩ := obstruction u b ρ 0
  exact hs.ne (tendsto_nhds_unique (claim _ (test_continuous u.t 0) _
    (test_bound u.t 0) (test_invariant u.t 0) hv) ht)

/-- Balanced raw labels without a common chart bound are dense. -/
theorem raw_zero {f : Labels → ℝ} (hf : Continuous f) (h : ∀ z, Balanced z → f z = 0)
    (α : Labels) : f α = 0 := by
  obtain ⟨β,ht,hb⟩ := exists_balanced_approximation α
  apply tendsto_nhds_unique ((hf.tendsto α).comp ht)
  exact tendsto_const_nhds.congr fun n => (h (β n) (hb n).balanced).symm

#print axioms obstruction
#print axioms no_factorization
#print axioms raw_zero

end ADM.Quantum.AntiWick.Infinite.Packet.SymbolTest
