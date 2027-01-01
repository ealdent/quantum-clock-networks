import MomentGraphBase

/-! # Iterated limits for arbitrary finite constraint words

The first limit removes the Taylor cutoff at fixed Mellin polynomial.
The second limit specializes the complex power. The curried filter
combines both operations without interchanging them. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Filter HJ
open scoped Topology Polynomial
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2130
open Order Order.Family


def graphFilter : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

private theorem iterated {u : ℕ → ℕ → ℂ} {v : ℕ → ℂ} {l : ℂ}
    (h : ∀ n, Tendsto (u n) atTop (𝓝 (v n))) (g : Tendsto v atTop (𝓝 l)) :
    Tendsto (fun i : ℕ × ℕ => u i.1 i.2) graphFilter (𝓝 l) := by
  intro S hS
  obtain ⟨T,hT,ho,hl⟩ := mem_nhds_iff.mp hS
  change ∀ᶠ i : ℕ × ℕ in (atTop : Filter ℕ).curry atTop, u i.1 i.2 ∈ S
  rw [eventually_curry_iff]
  filter_upwards [g.eventually (ho.mem_nhds hl)] with n hn
  exact (h n).eventually (mem_of_superset (ho.mem_nhds hn) hT)

variable (c a m : ℝ) (α : ℂ) {p : ℕ → Wave} {xs : List Op} {z : Q}

def wordValue (p : ℕ → Wave) (xs : List Op) (z : Q) : ℂ :=
  Complex.exp ((Taylor.phase c a m).value z) *
    readPower α z (Family.act (Taylor.run (frame c a m) xs) p)

def interim (p : ℕ → Wave) (xs : List Op) (z : Q) (n : ℕ) : ℂ :=
  Complex.exp ((Taylor.phase c a m).value z) *
    (sumWave (approximants α n) (Family.act (Taylor.run (frame c a m) xs) p)).val z

theorem taylor_first (ht : ∀ A ∈ xs, Twice A) (p : ℕ → Wave) (z : Q) (n : ℕ) :
    Tendsto (fun k => (Taylor.run id xs (polynomialWave c a m α p n k)).val z)
      atTop (𝓝 (interim c a m α p xs z n)) := by
  have h := Taylor.all_words c a m xs ht (sumWave (approximants α n) p) z
  rw [sumWave_act] at h
  exact h

theorem mellin_second (ht : ∀ A ∈ xs, Preserves (tower invariantRatio) (frame c a m A))
    (hp : p ∈ tower invariantRatio) (hz : ShapeTime.Regular z) :
    Tendsto (interim c a m α p xs z) atTop (𝓝 (wordValue c a m α p xs z)) :=
  (sumWave_limit α (preserves_run ht hp) hz).const_mul _

theorem graph_words (ht : ∀ A ∈ xs, Twice A)
    (hu : ∀ A ∈ xs, Preserves (tower invariantRatio) (frame c a m A))
    (hp : p ∈ tower invariantRatio) (hz : ShapeTime.Regular z) :
    Tendsto (fun i : ℕ × ℕ => (Taylor.run id xs (polynomialWave c a m α p i.1 i.2)).val z)
      graphFilter (𝓝 (wordValue c a m α p xs z)) :=
  iterated (u := fun n k => (Taylor.run id xs (polynomialWave c a m α p n k)).val z)
    (taylor_first c a m α ht p z) (mellin_second c a m α hu hp hz)

theorem graph_ADM (h : ADMword xs) (hp : p ∈ tower invariantRatio)
    (hz : ShapeTime.Regular z) :
    Tendsto (fun i : ℕ × ℕ => (Taylor.run id xs (polynomialWave c a m α p i.1 i.2)).val z)
      graphFilter (𝓝 (wordValue c a m α p xs z)) :=
  graph_words c a m α h.twice (h.preserves c a m _) hp hz

#print axioms taylor_first
#print axioms mellin_second
#print axioms graph_words
#print axioms graph_ADM
end ADM.Quantum.Response.Mellin
