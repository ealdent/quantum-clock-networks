import TorusCanonicalWordSensitivity
/-! # A well-separated answer requires different detector programs -/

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


open HJ.Flow (hubble)
variable {c₀ : ℝ} {V : R} {k : Spacelike V} {q : Menu c₀}
  {hc : 0 < hubble c₀} {t r : ℝ} {Y : Finset ↥neutral}

private theorem margin {a b ε : ℝ} (ha : |a-1| < ε) (hb : |b-0| < ε) :
    1 - 2*ε < |a-b| :=
  lt_of_lt_of_le (by linarith only [(abs_lt.mp ha).1,(abs_lt.mp hb).2] :
    1 - 2*ε < a-b) (le_abs_self _)

/-- When the programs share their reference, the detector table alone
    must account for the probability gap on the very same launch. -/
theorem Tested.price (ht : Tested P h n hc k q K Y ε t r l v α)
    (hi : Issued P h n m hc k q K Y ε) {x : Fock.Space} (hx : x ∈ K) (hu : ‖x‖ = 1)
    (W : Built P h n (hypothesis hc k t q))
    (Z : Built P h n (hypothesis hc k (t+r) q)) (hb : W.B = Z.B) :
    1 - 2*ε < price W Z * (l.travelA + v.travelA) := by
  obtain ⟨ζ,ξ,_,_,hs⟩ := ht.measured
  obtain ⟨y,hy,hd⟩ := hi.cover x hx hu
  let τ : Reading a := ⟨0,by rw [abs_zero]; exact w.pos.le⟩
  have hm : Pair.Matched s (Pair.frame s) := fun _ => rfl
  obtain ⟨hl,hr⟩ := hs x hx hu y hy hd _ hm τ
  have he : (hypothesis hc k t q).index = (hypothesis hc k (t+r) q).index := by
    simp only [hypothesis,Trial.ofGraph]
  have gap := margin (a:=ev (arrived ρ w h (Pair.frame s) τ y) (effect W l v α 0))
    (b:=ev (arrived ρ w h (Pair.frame s) τ y) (effect Z l v α 0))
    (hl W).law (hr Z).law
  exact gap.trans_le (probability_change (W:=W) (Z:=Z) he hb l v α
    (arrived_unit ρ w h (Pair.frame s) τ (hi.entries y hy).2))

theorem Tested.different (ht : Tested P h n hc k q K Y ε t r l v α)
    (hi : Issued P h n m hc k q K Y ε) {x : Fock.Space} (hx : x ∈ K) (hu : ‖x‖ = 1)
    (he : ε ≤ 1/2)
    (W : Built P h n (hypothesis hc k t q))
    (Z : Built P h n (hypothesis hc k (t+r) q)) (hb : W.B = Z.B) :
    values P h W.A ≠ values P h Z.A := by
  intro h₀
  have hp := ht.price hi hx hu W Z hb
  rw [Coherent.price,h₀,sub_self,norm_zero,mul_zero,zero_div,zero_mul] at hp
  linarith only [hp,he]

/-- A single finite bank of rational tables serves all epochs at this h.
    It is built independently of the candidate epochs and of the inputs. -/
theorem catalog_epochs {N M : ℝ → ℕ} (hM : Tendsto M (𝓝[>] 0) atTop)
    (P : Apparatus ρ w D) (hc : 0 < hubble c₀) (k : Spacelike V) (q : Menu c₀) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ F : Finset (Rationals P h), Catalog P h (N h) (M h) F ∧
      ∀ t r : ℝ, ∃ W : Built P h (N h) (hypothesis hc k t q),
        ∃ Z : Built P h (N h) (hypothesis hc k r q),
          W.B = Z.B ∧ W.A ∈ F ∧ Z.A ∈ F ∧ W.B ∈ F := by
  filter_upwards [self_mem_nhdsWithin,in_budget hM hc k q] with h hh hb
  obtain ⟨F,hF⟩ := catalog_exists P (show 0 < h from hh) (N h) (M h)
  refine ⟨F,hF,fun t r => hF.both (hb t) (hb r) ?_⟩
  simp only [Trial.standard,hypothesis,Trial.ofGraph]

#print axioms Tested.price
#print axioms Tested.different
#print axioms catalog_epochs

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
