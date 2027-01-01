import ScalarWardCenter

/-!
# Two ways to check the pure commutator theorem

One may test the weak mixed brackets or just square norms of finite
commutator combinations. In the latter form ordinary uncommuted words
never enter the covariance, bounds or regularity assumptions.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Commutator
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]


variable {A : Scheme E}

theorem exchange_change (A : Scheme E) (X : Drift) (f : Fin 4 → R) (n : ℕ) :
    state A (Depth.change A X f - Depth.change A X (f ∘ Equiv.swap (first 2) (next 2))) n =
      variation A n X f := by
  simp only [Depth.change,state,Pi.sub_apply,LinearMap.sub_apply,Finset.sum_apply,
    LinearMap.sum_apply,variation,out,exchange_apply,Finset.sum_sub_distrib,plain_apply]
  congr 1
  symm
  apply Finset.sum_equiv (Equiv.swap (first 2) (next 2)) (by simp)
  intro l _
  rw [update_swap,Function.comp_apply,Equiv.swap_apply_self]

theorem from_mixed (hs : Weak A 4) : Ward A := by
  intro X f g
  obtain ⟨D,hd⟩ := hs X
  have hr (v : Fin 4 → R) :=
    (Depth.responds hd (by decide) v).sub
      (Depth.responds hd (by decide) (v ∘ Equiv.swap (first 2) (next 2)))
  simpa only [exchange_change] using hd.cross (hr f) (hr g)

def swing (A : Scheme E) (X : Drift) (f g : Fin 4 → R) (n : ℕ) : ℝ :=
  let x := out A 2 n f + out A 2 n g
  let y := variation A n X f + variation A n X g
  ‖x+y‖^2 - ‖x-y‖^2

def Squares (A : Scheme E) : Prop :=
  ∀ X f g, Tendsto (swing A X f g) atTop (𝓝 0)

def row (A : Scheme E) (X : Drift) (f g : Fin 4 → R) (n : ℕ) : ℝ :=
  ⟪variation A n X f,out A 2 n g⟫_ℝ + ⟪out A 2 n f,variation A n X g⟫_ℝ

theorem swing_eq (A : Scheme E) (X : Drift) (f g : Fin 4 → R) (n : ℕ) :
    swing A X f g n = 2 * row A X f f n + 4 * row A X f g n + 2 * row A X g g n := by
  simp only [swing,row,← real_inner_self_eq_norm_sq,inner_add_left,inner_sub_left,
    inner_add_right,inner_sub_right]
  rw [real_inner_comm (out A 2 n f) (variation A n X f),
    real_inner_comm (out A 2 n g) (variation A n X g),
    real_inner_comm (out A 2 n g) (variation A n X f),
    real_inner_comm (out A 2 n f) (variation A n X g)]
  ring

theorem squares_iff : Squares A ↔ Ward A := by
  constructor
  · intro hs X f g
    change Tendsto (row A X f g) atTop (𝓝 0)
    have he := (((hs X f g).sub ((hs X f f).div_const 4)).sub ((hs X g g).div_const 4)).div_const 4
    simp only [zero_div,sub_zero] at he
    apply he.congr'
    filter_upwards with n
    simp only [swing_eq]
    ring
  · intro hs X f g
    have ht (v w) : Tendsto (row A X v w) atTop (𝓝 0) := hs X v w
    have he := (((ht f f).const_mul 2).add ((ht f g).const_mul 4)).add ((ht g g).const_mul 2)
    rw [show swing A X f g = _ from funext (swing_eq A X f g)]
    simpa only [mul_zero,add_zero] using he

theorem moment_zero (hs : Squares A) (hm : FiniteMoments A 2)
    (hr : Lower (out A 2)) (hb : Between A) (f g : R) (w : List R) (he : w.length=2) :
    Tendsto (fun n => (A n).moment f g ((A n).word w)) atTop (𝓝 0) := by
  have hv := (squares_iff.mp hs).vanish hm.second hr hb f g w he
  unfold Fades at hv
  simpa only [Stage.moment_sq,zero_pow (by decide : 2 ≠ (0:ℕ))] using hv.pow 2

#print axioms from_mixed
#print axioms squares_iff
#print axioms moment_zero
end ADM.Quantum.ScalarWard.Commutator
