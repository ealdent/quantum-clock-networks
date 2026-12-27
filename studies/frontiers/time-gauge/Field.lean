import Frontiers.time_gauge.extensions.Regimes
import Frontiers.time_gauge.many.Whole

/-! A statement directly about the constrained field. Its two-copy
measurement is conditional on the chosen three energy coordinates. -/
namespace SizeRead
open Complex Filter Topology Never Modes
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def sample (x : Fin 3 → States ι) (Ψ : ℝ → States ι) (s : ℝ) : Triple :=
  fun i => inner ℂ (x i) (Ψ s)

def signature (k q e : ℝ) (u : Triple) (f : ℝ → Triple) :=
  (¬ fits f ↔ 0 ≤ q ∧ q ≤ 1/3) ∧
  ((∃ b, Tendsto (fun s => score (f s)) atTop (𝓝 b)) ↔ fits f) ∧
  (0 ≤ q → q ≤ 1/3 →
    0 < ‖fringe (remaining k q e u)‖ ∧
    swing f ‖fringe (remaining k q e u)‖ ∧
    ∀ (y : ℝ → ℝ) (b δ : ℝ), Tendsto y atTop (𝓝 b) →
      ((∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, |score (f s)-y s| < δ+ε) ↔
        ‖fringe (remaining k q e u)‖ + |b| ≤ δ))

theorem classify {k q e : ℝ} {u : Triple} {f : ℝ → Triple}
    (hk : 0 < k) (he : 0 < e) (nz : ∀ i, u i ≠ 0) (g : growing k q e u f) :
    signature k q e u f := by
  refine ⟨visible_iff hk he nz g,measured_iff hk he nz g,?_⟩
  intro h b
  have v := swings hk he b (nz 0) g
  exact ⟨positive hk he h nz,v,fun _ _ _ c => sharp v c⟩

theorem field {m k q : ℝ} (m0 : 0 < m) (k0 : 0 < k) (q0 : -1 < q)
    {x : Fin 3 → States ι} (hx : ∀ i, calm m (x i) = (level (2*m) i : ℂ) • x i)
    {Ψ Ψ' : ℝ → States ι} (h1 : ∀ s, 1 ≤ s → HasDerivAt Ψ (Ψ' s) s)
    (h2 : ∀ s, 1 ≤ s → HasDerivAt Ψ'
      (-((((k * s ^ q) ^ 2 : ℝ) : ℂ) • Ψ s + calm m (Ψ s))) s) :
    ∃ u v : Triple,
      (∀ i, Tendsto (fun s =>
        (Real.sqrt (pace k q (level (2*m) i) s) : ℂ) * sample x Ψ s i -
        (exp (-(I * phases k q (2*m) s i)) * u i +
          exp (I * phases k q (2*m) s i) * v i)) atTop (𝓝 0)) ∧
      (∀ i, ‖u i‖^2 - ‖v i‖^2 = Exact.current
        (fun s => sample x Ψ s i) (fun s => sample x Ψ' s i) 1) ∧
      ((∀ i, v i = 0) → (∀ i, u i ≠ 0) →
        signature k q (2*m) u (sample x Ψ)) := by
  have a := fun i s hs => Whole.amplitude (hx i) (h1 s hs) (h2 s hs)
  have pos (i : Fin 3) : 0 ≤ level (2*m) i := by unfold level;positivity
  choose u v l c using fun i => Never.splits k0 q0 (pos i)
    (fun s hs => (a i s hs).1) fun s hs => (a i s hs).2
  refine ⟨u,v,l,c,fun back nz => classify k0 (by positivity) nz ?_⟩
  intro i
  simpa only [sample,back,mul_zero,add_zero] using l i

end
end SizeRead
