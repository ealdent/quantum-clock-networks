import ScalarWardBlocks

/-!
# Scalar covariance in two spatial directions

At arbitrary arity the only spatial fields tested here are 01-plane
fields. The proof separates the full Gram identity along axis 0 from
the diagonal tests on a moving label with all other profiles fixed.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Depth
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 275000
set_option maxHeartbeats 1700000

variable {ι : Type} [DecidableEq ι] [Fintype ι] {o i : ι} {q a b : R}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E}


def vary (T : Net ι E) (n : ℕ) (X : Drift) (f : ι → R) :=
  ∑ i, T n (Function.update f i (act X (f i)))

def Plane (T : Net ι E) : Prop :=
  ∀ (X : Drift), X 2 = 0 → ∀ (f g : ι → R), Tendsto (fun n =>
    ⟪vary T n X f,T n g⟫_ℝ + ⟪T n f,vary T n X g⟫_ℝ) atTop (𝓝 0)

theorem Plane.tracks (hs : Plane T) : Tracks 1 T := by
  have e (u : R) (n : ℕ) (f : ι → R) :
      response (fun _ => 0) u (T n) f = vary T n (u • axis 0) f := by
    simp only [response,zero_smul,add_zero,vary,along]
  intro u f g _ _
  simp only [e]
  exact hs _ (by rw [Pi.smul_apply,axis_off (by decide : (0:Axis) ≠ 2),smul_zero]) f g

theorem Plane.diag (hs : Plane T) (X : Drift) (hx : X 2 = 0) (f : ι → R) :
    Tendsto (fun n => ⟪vary T n X f,T n f⟫_ℝ) atTop (𝓝 0) := by
  have h := (hs X hx f f).div_const 2
  rw [zero_div] at h
  apply h.congr'
  filter_upwards with n
  rw [real_inner_comm (T n f)]
  ring

theorem Plane.rows (hs : Plane T) (o : ι) : Rows o T := by
  intro f X hx he p u
  have h := hs.diag (p • X) (by rw [Pi.smul_apply,hx,smul_zero]) (Function.update f o u)
  apply h.congr'
  filter_upwards with n
  rw [vary,Finset.sum_eq_single o]
  · rw [Function.update_self,act_smul,Function.update_idem]
    rfl
  · intro j _ hj
    apply (T n).map_coord_zero j
    rw [Function.update_self,Function.update_of_ne hj,act_smul,he j hj,mul_zero]
  · simp

theorem Plane.vanish (hs : Plane T) (hio : i ≠ o) (hc : Caps T) (hr : Lower T)
    (hd : Contact o i T) (he : Trade o i T) (f : ι → R) :
    Fades (fun n => T n f) :=
  group_vanish hio hc hr hs.tracks (hs.rows o) hd he f

variable {A : Scheme E} {k : ℕ}

theorem vary_state (A : Scheme E) (o i : Fin k) (X : Drift) (f : Fin k → R) (n : ℕ) :
    state A (change A X f - change A X (f ∘ Equiv.swap o i)) n =
      vary (exchange A o i) n X f := by
  simp only [change,state,Pi.sub_apply,LinearMap.sub_apply,Finset.sum_apply,
    LinearMap.sum_apply,vary,exchange_apply,Finset.sum_sub_distrib,plain_apply]
  congr 1
  symm
  apply Finset.sum_equiv (Equiv.swap o i) (by simp)
  intro l _
  rw [update_swap,Function.comp_apply,Equiv.swap_apply_self]

def PlaneTests (A : Scheme E) (j : ℕ) :=
  ∀ X : Drift, X 2=0 → ∃ D, Tests A j X D

theorem PlaneTests.plane (hs : PlaneTests A k) (o i : Fin k) :
    Plane (exchange A o i) := by
  intro X hx f g
  obtain ⟨D,hd⟩ := hs X hx
  have hr (v : Fin k → R) := (responds hd (by omega) v).sub
    (responds hd (by omega) (v ∘ Equiv.swap o i))
  simpa only [vary_state] using hd.cross (hr f) (hr g)

#print axioms Plane.rows
#print axioms Plane.vanish
#print axioms PlaneTests.plane
end ADM.Quantum.ScalarWard.Depth
