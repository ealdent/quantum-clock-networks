import LapseShellLocal
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # What the kinetic double commutator implies on a cyclic probe

Real totality is needed only on velocity differences. In particular it is
not an assertion that real functions are dense in a complex Hilbert space.
All sandwiches may be interpreted as forms.
-/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

namespace Study
variable {E S : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CommRing S] {d a : ℕ}

variable (u : Study S E) (w : Waves d S)

/-- The full real mixed double commutator [[H_N,F_p],G] on ψ,
written using y = Gψ and F_p Gψ = G F_pψ. -/
def mixed (N p : S) (y : u.D) : ℝ :=
  realPair (u.H N u.ψ) (u.F p y.val) - realPair (u.F p u.ψ.val) (u.H N y)
  - realPair y.val (u.hit N p) + realPair (u.F p y.val) (u.H N u.ψ)

/-- Only the indicated matrix elements of symmetry are used. -/
def Symmetric : Prop :=
  ∀ N, Pulse w N → ∀ p (y : u.D),
    realPair (u.F p u.ψ.val) (u.H N y) = realPair (u.hit N p) y.val ∧
    realPair (u.H N u.ψ) (u.F p y.val) = realPair (u.base N p) y.val

theorem mixed_eq (hs : u.Symmetric w) {N : S} (hN : Pulse w N) (p : S) (y : u.D) :
    u.mixed N p y = -2 * realPair (u.velocity N p) y.val := by
  obtain ⟨h₁,h₂⟩ := hs N hN p y
  unfold mixed
  rw [flip y.val,flip (u.F p y.val),h₁,h₂]
  simp only [velocity,realPair,inner_sub_left,Complex.sub_re]
  ring

/-- The indicator of the contact is a real *linear* functional of p²,
not a presumed positive norm of the DeWitt form. -/
def Kinetic (Γ : S →+ ℝ) : Prop :=
  ∀ p, u.mixed 1 p ⟨u.F p u.ψ.val,u.keeps p⟩ = -2 * Γ (p*p)

theorem contact_of_kinetic (hs : u.Symmetric w) {Γ : S →+ ℝ} (h : u.Kinetic Γ) :
    (u.table w).Contact |Γ 1| := by
  intro k
  have he (p : S) : realPair (u.velocity 1 p) (u.F p u.ψ.val) = Γ (p*p) := by
    have hp := h p
    rw [u.mixed_eq w hs (.inl rfl)] at hp
    exact mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) hp
  change _ ≤ |realPair (u.velocity 1 (w.c k)) (u.F (w.c k) u.ψ.val) +
    realPair (u.velocity 1 (w.s k)) (u.F (w.s k) u.ψ.val)|
  rw [he,he,←map_add,w.circle]

/-- A weak form of ultralocality for the given family of real position
insertions. Γ_N(F_p,G)=Γ_1(F_(Np),G), for all test insertions G. -/
def Matches (T : Set u.D) : Prop :=
  ∀ N, Pulse w N → ∀ p, ∀ y ∈ T, u.mixed N p y = u.mixed 1 (N*p) y

def Separates (T : Set u.D) : Prop :=
  ∀ N, Pulse w N → ∀ p, (∀ y ∈ T, realPair (u.velocity N p - u.velocity 1 (N*p)) y.val = 0) →
  u.velocity N p = u.velocity 1 (N*p)

theorem local_of_mixed (hs : u.Symmetric w) {T : Set u.D}
    (hm : u.Matches w T) (ht : u.Separates w T)
    (ha : ∀ p q, u.velocity 1 (p+q) = u.velocity 1 p + u.velocity 1 q) : u.Local w := by
  let L : S →+ E := ⟨⟨u.velocity 1,by
    have hh := ha 0 0
    rw [add_zero] at hh
    exact (add_left_cancel ((add_zero _).trans hh)).symm⟩,ha⟩
  refine ⟨L,fun N hN p => ht N hN p ?_⟩
  intro y hy
  have h := hm N hN p y hy
  rw [u.mixed_eq w hs hN,u.mixed_eq w hs (.inl rfl)] at h
  have he := mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) h
  simp only [realPair,inner_sub_left,Complex.sub_re,sub_eq_zero]
  exact he

/-- A practical separation test. Velocity differences lie in the real
closure of the test vectors Gψ. -/
theorem separates_of_closure {T : Set u.D}
    (hd : ∀ N, Pulse w N → ∀ p,
      u.velocity N p - u.velocity 1 (N*p) ∈ closure (Subtype.val '' T)) :
    u.Separates w T := by
  intro N hN p h
  let v := u.velocity N p - u.velocity 1 (N*p)
  have hc : IsClosed {x : E | realPair v x = 0} :=
    isClosed_eq (Complex.continuous_re.comp (Continuous.inner (𝕜:=ℂ) continuous_const continuous_id)) continuous_const
  have hv : v ∈ {x : E | realPair v x = 0} := by
    refine closure_minimal ?_ hc (hd N hN p)
    rintro _ ⟨y,hy,rfl⟩
    exact h y hy
  change realPair v v = 0 at hv
  rw [show realPair v v = ‖v‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) v] at hv
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hv))

theorem no_mixed (hd : 0 < d) (he : 2 ≤ d+a) (hs : u.Symmetric w)
    {T : Set u.D} (hm : u.Matches w T) (ht : u.Separates w T)
    (ha : ∀ p q, u.velocity 1 (p+q) = u.velocity 1 p + u.velocity 1 q)
    {Γ : S →+ ℝ} (hc : u.Kinetic Γ) (hn : Γ 1 ≠ 0)
    (hf : (u.table w).Mass a) {R C : ℝ} (hb : u.Bounded w R)
    (hl : u.Spatial w (d+a-1) C) : False :=
  no_fixed hd he (u.local_of_mixed w hs hm ht ha) hb hf
    (abs_pos.mpr hn) (u.contact_of_kinetic w hs hc) hl

end Study
#print axioms Study.local_of_mixed
#print axioms Study.separates_of_closure
#print axioms Study.contact_of_kinetic
#print axioms Study.no_mixed
end ADM.LapseShell
