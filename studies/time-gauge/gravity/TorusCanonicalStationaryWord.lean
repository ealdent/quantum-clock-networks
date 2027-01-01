import TorusCanonicalStationaryPair

/-! # Products of any fixed length in the actual operator order -/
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

/-- The first letter is the leftmost operator. Repeated letters query
the same hardware, and readings are free to coincide or change order. -/
def word (D : instruments → Reading a → End) :
    List instruments → (ℕ → Reading a) → End
  | [], _ => 1
  | P :: L, τ => D P (τ 0) * word D L (fun k => τ (k+1))

def reachable (s c a : ℝ) (K : Set ↥neutral) : List instruments → Set ↥neutral
  | [] => K
  | P :: L => outputs s c a P (reachable s c a K L)

theorem compact_reachable (s c a : ℝ) (hK : IsCompact K) (L : List instruments) :
    IsCompact (reachable s c a K L) := by
  induction L with
  | nil => exact hK
  | cons P L ih => exact compact_outputs s c a P ih

theorem word_mem (s c : ℝ) (L : List instruments) (τ : ℕ → Reading a) {x : ↥neutral}
    (hx : x ∈ K) : word (free s c) L τ x ∈ reachable s c a K L := by
  induction L generalizing τ with
  | nil => exact hx
  | cons P L ih => exact output_mem s c P (τ 0) (ih (fun k => τ (k+1)))

theorem ordered (L : List instruments)
    (hp : ∀ P ∈ L, Supported A P.val) (hb : ∀ P ∈ L, ‖P.val‖ ≤ 1)
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K, ∀ τ : ℕ → Reading a,
      ‖word (actual ρ w β h n m) L τ (dial s c A 0 x) -
        dial s c A 0 (word (free s c) L τ x)‖ < ε := by
  induction L generalizing ε with
  | nil =>
    refine Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ _ _ _ _ _ => ?_
    simpa only [word,ContinuousLinearMap.one_apply,sub_self,norm_zero] using he
  | cons P L ih =>
    have hs := hp P (List.mem_cons_self ..)
    have hc := hb P (List.mem_cons_self ..)
    filter_upwards [ih (fun Q hQ => hp Q (List.mem_cons_of_mem _ hQ))
        (fun Q hQ => hb Q (List.mem_cons_of_mem _ hQ)) (half_pos he),
      one ρ w hs hc (compact_reachable s c a hK L) (half_pos he)] with n hn hn'
    filter_upwards [hn,hn',Pointer.far A] with m hm hm' hd
    filter_upwards [hm,hm'] with h hh hh' β hβ x hx τ
    rw [word,word,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
    exact step (T:=actual ρ w β h n m P (τ 0)) (actual_norm ρ w hs hc hd.1 n β h (τ 0))
      (hh β hβ x hx (fun k => τ (k+1))) (hh' β hβ _ (word_mem s c L (fun k => τ (k+1)) hx) (τ 0))

#print axioms compact_reachable
#print axioms ordered
end ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
