import SliceMultiTransportEvent
import SliceMultiCommute

/-! # Observable selection on the evolving space -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Multi.Transport
open Pair Sample Dressed
open Sample.Binary (weights site)
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE
variable {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (F : Bool → Frame) (i₀ : Bool) (Q L : Op E) (h : ℝ)
  (A : Path E) (T : Surface → ℝ)
  {S : Finset X} {N M : X → ℝ} {B C : X → X}
  (hn : Regular S ℝ N) (hb : Regular S X B)
  (hm : Regular S ℝ M) (hc : Regular S X C)

theorem lift_iff :
    Commute (lift F i₀ h A T S L) (gen F i₀ (weights Q) h A T hn hb) ↔
      Commute (post (chart F i₀) S L : Module.End ℂ ↥(domain (chart F i₀) S E))
        (Multi.gen F i₀ (weights Q) h hn hb) := by
  let e := dress A h T (chart F i₀) S
  let R : Module.End ℂ ↥(domain (chart F i₀) S E) := post (chart F i₀) S L
  let G := Multi.gen F i₀ (weights Q) h hn hb
  change Commute (e.conj R) (e.conj G) ↔ Commute R G
  have he (U V : Module.End ℂ ↥(domain (chart F i₀) S E)) :
      e.conj U * e.conj V = e.conj (U*V) := by
    apply LinearMap.ext
    intro Ψ
    simp only [Module.End.mul_apply,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  change e.conj R * e.conj G = e.conj G * e.conj R ↔ R*G = G*R
  rw [he,he,EmbeddingLike.apply_eq_iff_eq]

def tested : Prop :=
  let R := lift F i₀ h A T site L
  Commute R (gen F i₀ (weights Q) h A T (regular_one site) (regular_zero site)) ∧
    ∀ i : Fin 3, Commute R
      (gen F i₀ (weights Q) h A T (regular_pulse site (i,false)) (regular_zero site))

theorem tested_iff {z : Jet} (hz : z ∈ common F)
    (hd : (F false).g z.1 ≠ (F true).g z.1) (hh : h ≠ 0) :
    tested F i₀ Q L h A T ↔ Commute L Q := by
  rw [← Multi.tested_iff F i₀ Q L h hz hd hh]
  simp only [tested,Multi.tested,lift_iff]

theorem all_lifts {Ψ : ↥(space A h T (chart F i₀) S)}
    (hp : Q*Q = Q) (hh : h ≠ 0) (hs : Solves F i₀ (weights Q) h A T Ψ) :
    Solves F i₀ (weights Q) h A T (lift F i₀ h A T S L Ψ) := by
  rw [solves_iff] at hs ⊢
  rw [lift,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  exact hs.post_all hh (binary hp) (complete _) L
#print axioms lift_iff
#print axioms tested_iff
#print axioms all_lifts

end Multi.Transport

end ADM.Slice
