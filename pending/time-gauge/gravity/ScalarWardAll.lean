import ScalarWardBrackets

/-!
# The scalar commutator obstruction at every finite depth

Only the commutator vectors enter the boundedness, polarized Ward,
regularity and locality assumptions of the first theorem.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Commutator
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]


variable {A : Scheme E}
variable {k : ℕ}

theorem all_depths (hc : Second A k) (hr : Lower (out A k))
    (hs : Depth.Plane (out A k)) (hd : Off A k) (he : BetweenAt A k)
    (f g : R) (w : List R) (hw : w.length=k) :
    Fades (fun n => (A n).bracket f g ((A n).word w)) := by
  subst k
  have hv := hs.vanish (distinct w.length).symm (out_caps hc) hr
    (out_contact hd) he.trade (listInput f g w)
  simpa only [out_list] using hv

theorem regulated (hc : Second A k) (hr : Smeared A)
    (hs : Depth.Plane (out A k))
    (h₀ : WeakAt A (k+2) k) (h₁ : WeakAt A (k+1) (k+1))
    (f g : R) (w : List R) (hw : w.length=k) :
    Fades (fun n => (A n).bracket f g ((A n).word w)) :=
  all_depths hc (exchange_regular hr _ _).lower hs h₀.off (betweenAt h₀ h₁) f g w hw

theorem mixed (hc : Second A k) (hr : Smeared A) (hs : Depth.PlaneTests A (k+2))
    (h₀ : WeakAt A (k+2) k) (h₁ : WeakAt A (k+1) (k+1))
    (f g : R) (w : List R) (hw : w.length=k) :
    Fades (fun n => (A n).bracket f g ((A n).word w)) :=
  regulated hc hr (hs.plane _ _) h₀ h₁ f g w hw

theorem shift (hc : Second A k) (hr : Lower (out A k))
    (hs : Depth.Plane (out A k)) (hd : Off A k) (he : BetweenAt A k)
    (f g : R) (w : List R) (hw : w.length=k) {z : ∀ n, E n}
    (ht : Fades (fun n => z n - (A n).bracket f g ((A n).word w))) : Fades z := by
  simpa only [sub_add_cancel] using ht.add (all_depths hc hr hs hd he f g w hw)

theorem reads {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (hc : Second A k) (hr : Lower (out A k)) (hs : Depth.Plane (out A k))
    (hd : Off A k) (he : BetweenAt A k)
    (f g : R) (w : List R) (hw : w.length=k) {z : Z} {S : Set Z}
    (ht : ∀ x ∈ S, ∃ y : ∀ n, E n, Capped y ∧
      Tendsto (fun n => ⟪y n,(A n).bracket f g ((A n).word w)⟫_ℝ)
        atTop (𝓝 ⟪x,z⟫_ℝ))
    (hz : z ∈ closure (Submodule.span ℝ S : Set Z)) : z = 0 :=
  inner_self_eq_zero.mp ((all_depths hc hr hs hd he f g w hw).read ht z hz)

/-- A survivor forces unbounded commutator norms at a single fixed
choice of labels and at the very same depth. -/
theorem cost (hr : Lower (out A k)) (hs : Depth.Plane (out A k))
    (hd : Off A k) (he : BetweenAt A k)
    (f g : R) (w : List R) (hw : w.length=k)
    (hh : ¬ Fades (fun n => (A n).bracket f g ((A n).word w))) :
    ∃ u v : R, ∃ l : List R, l.length=k ∧ ∀ B : ℝ, 0 ≤ B →
      ∃ n, B < ‖(A n).bracket u v ((A n).word l)‖ := by
  have h : ¬ Second A k := fun hc => hh (all_depths hc hr hs hd he f g w hw)
  unfold Second Capped at h
  push_neg at h
  exact h

#print axioms all_depths
#print axioms regulated
#print axioms mixed
#print axioms shift
#print axioms reads
#print axioms cost
end ADM.Quantum.ScalarWard.Commutator
