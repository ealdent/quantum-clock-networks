import TorusCanonicalWordBudget
/-! # Arbitrary sequences of late comparisons, with restoring words chosen first -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index probeFactor)
open ADM.Slice.GraphFlux.ProperNormal.Horizon
open ADM.Slice.Pointer (Ports Gate)
open ADM.Slice.Block (join)
open Fock.Lift (Reserve)
open Pair.Sample (IsPOVM ev)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C h : ℝ} {P : Apparatus ρ w D}
  {N : ℝ → ℕ} {n m : ℕ} {b : Trial} {α : ℝ} {β : ScaleTT.Frame}
  {l v : Word}


open HJ.Flow (hubble size)
local notation "κ₀" => ADM.Slice.GraphFlux.ProperNormal.Horizon.sensitivity
variable {M : ℝ → ℕ} {c₀ : ℝ} {V : R} {k : Spacelike V} {q : Menu c₀}
  {hc : 0 < hubble c₀} {t r : ℝ}

/-- Word choices made for the proposed pair of epochs. They do not
    depend on h, the compact preparation set, or the error tolerance. -/
structure Design (hc : 0 < hubble c₀) (k : Spacelike V) (q : Menu c₀) (t r : ℝ) where
  cost : ℕ
  l : Word
  v : Word
  α : ℝ
  restore : Reversible l v (8*cost+4)
  confinedL : l.confined 1
  confinedV : v.confined 1
  reliable : Reliable hc k q t r l v α

theorem designs (hc : 0 < hubble c₀) (k : Spacelike V) :
    ∃ q : Menu c₀, ∃ T : ℝ, ∀ t, T ≤ t → ∀ r, 0 < r → Nonempty (Design hc k q t r) := by
  obtain ⟨q,hq⟩ := coherent_upper hc k
  obtain ⟨T,hT⟩ := eventually_atTop.mp hq
  refine ⟨q,T,?_⟩
  intro t ht r hr
  have hp : 0 < 16 * κ₀ * lag c₀ r :=
    mul_pos (mul_pos (by norm_num) ADM.Slice.GraphFlux.ProperNormal.Horizon.sensitivity_pos)
      (lag_pos hc hr)
  obtain ⟨m,hm⟩ := exists_nat_gt (π * size c₀ t / (16 * κ₀ * lag c₀ r))
  have hs : π * size c₀ t ≤ 16 * κ₀ * m * lag c₀ r := by
    rw [mul_right_comm (16 * κ₀),mul_comm (16 * κ₀ * lag c₀ r)]
    exact ((div_lt_iff₀ hp).mp hm).le
  obtain ⟨l,v,α,hl,hv,hw,he⟩ := (hT t ht r hr m).2.2 hs
  exact ⟨m,l,v,α,hl,hv,hw,he⟩

theorem Issued.run {Y : Finset ↥neutral} (hi : Issued P h n m hc k q K Y ε)
    (p : Design hc k q t r) (hp : 8*p.cost+4 ≤ m) :
    Tested P h n hc k q K Y ε t r p.l p.v p.α :=
  hi.test (p.restore.wl.trans hp) (p.restore.vl.trans hp)
    p.restore.left.left p.restore.right.left p.reliable

/-- No a priori restriction on the growth of epochs or the decay of lags.
    The index actually reached at h depends on the sequence and controls,
    but is chosen before any accuracy target or compact set of inputs. -/
theorem Capacity.sequence (hC : Capacity P N M) (hM : Tendsto M (𝓝[>] 0) atTop)
    (hc : 0 < hubble c₀) (k : Spacelike V) :
    ∃ q : Menu c₀, ∃ T : ℝ, ∀ t r : ℕ → ℝ, (∀ i, T ≤ t i) → (∀ i, 0 < r i) →
      ∃ p : ∀ i, Design hc k q (t i) (r i), ∃ index : ℝ → ℕ,
        Tendsto index (𝓝[>] 0) atTop ∧
        ∀ K : Set Fock.Space, ∀ hK : IsCompact K, ∀ ε : ℝ, 0 < ε →
          ∀ᶠ h in 𝓝[>] (0:ℝ),
            Issued P h (N h) (M h) hc k q K (shelf P hK h) ε ∧
            ∀ i, i ≤ index h → 8*(p i).cost+4 ≤ M h ∧
              Tested P h (N h) hc k q K (shelf P hK h) ε (t i) (r i) (p i).l (p i).v (p i).α := by
  obtain ⟨q,T,ht⟩ := designs hc k
  refine ⟨q,T,?_⟩
  intro t r hn hr
  let p := fun i => Classical.choice (ht _ (hn i) _ (hr i))
  obtain ⟨I,hI,hi⟩ := Pair.Sequence.diagonal
    (fun h n => ∀ i ∈ Finset.range (n+1), 8*(p i).cost+4 ≤ M h)
    (fun n => (eventually_all_finset _).mpr fun i _ => hM.eventually (eventually_ge_atTop _))
  refine ⟨p,I,hI,?_⟩
  intro K hK ε he
  filter_upwards [hi,hC.issued hM hc k q hK he] with h hm hh
  refine ⟨hh,?_⟩
  intro i hi
  have h₁ := hm i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact ⟨h₁,hh.run (p i) h₁⟩

#print axioms designs
#print axioms Issued.run
#print axioms Capacity.sequence

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
