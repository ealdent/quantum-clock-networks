import GowdySingleDecode

/-!
# One-site prediction model with unknown momentum radius

The two positive parameters are the radius and the final chart time.
The launch time is fixed. The diagonal in this parameter space carries
no special degeneracy assumption.
-/
noncomputable section
namespace ADM.Gowdy.LocalCode
open Set
open Weyl (Time)
open Single (Point Pair axes signal signal_cont response response_cont response_bound
  response_pos response_sq Code model model_inj model_cont)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

def responseAt (i : ℕ) (s : Time) (a : Pair) (z : Point) : ℝ :=
  z.1.val * signal i a (s,z.2)

def Separates (i : ℕ) (s : Time) (K : Set Point) : Prop :=
  ∀ z ∈ K, ∀ w ∈ K,
    (∀ a ∈ axes, responseAt i s a z ^ 2 = responseAt i s a w ^ 2) → z = w

def rectangle (m M a b : ℝ) : Set Point :=
  {z | z.1.val ∈ Icc m M ∧ z.2.val ∈ Icc a b}

abbrev Setting := ↥axes

instance setting_nonempty : Nonempty Setting := ⟨⟨(1,0),by simp [axes]⟩⟩

abbrev Letter := Setting × Bool

theorem responseAt_cont (i : ℕ) (s : Time) (a : Pair) :
    Continuous (responseAt i s a) :=
  (continuous_subtype_val.comp continuous_fst).mul
    ((signal_cont i a).comp (continuous_const.prodMk continuous_snd))

structure Design (i : ℕ) (s : Time) (K : Set Point) where
  separates : Separates i s K
  c : ℝ
  pos : 0 < c
  small : ∀ z ∈ K, ∀ a ∈ axes, |c * responseAt i s a z| < Real.pi/2

variable {i : ℕ} {s : Time} {K : Set Point}

theorem design (hK : IsCompact K) (hs : Separates i s K) : Nonempty (Design i s K) := by
  let g := fun z => ∑ a ∈ axes, |responseAt i s a z|
  have hg : Continuous g := continuous_finset_sum _ fun a _ => (responseAt_cont i s a).abs
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  let c := (Real.pi/2) / (1+|B|)
  have hc : 0 < c := by unfold c; positivity
  have he : c*(1+|B|) = Real.pi/2 := div_mul_cancel₀ _ (by positivity)
  refine ⟨⟨hs,c,hc,?_⟩⟩
  intro z hz a ha
  have hf : |responseAt i s a z| ≤ g z :=
    Finset.single_le_sum (f := fun j => |responseAt i s j z|) (fun _ _ => abs_nonneg _) ha
  have hg' : g z ≤ |B| := (le_abs_self _).trans ((by
    simpa only [Real.norm_eq_abs] using hB z hz : |g z| ≤ B).trans (le_abs_self B))
  rw [abs_mul,abs_of_pos hc,←he]
  exact mul_lt_mul_of_pos_left (by linarith only [hg',hf]) hc

namespace Design
variable (d : Design i s K)

def readings (z : Point) (j : Setting) : ℝ :=
  response (d.c * responseAt i s j.val z)

theorem readings_cont (j : Setting) : Continuous (fun z => d.readings z j) :=
  response_cont.comp (continuous_const.mul (responseAt_cont i s j.val))

theorem readings_branch {z : Point} (hz : z ∈ K) (j : Setting) :
    0 < d.readings z j ∧ d.readings z j ≤ 1/2 :=
  ⟨response_pos (d.small z hz _ j.property),(le_abs_self _).trans (response_bound _)⟩

theorem identify {z w : Point} (hz : z ∈ K) (hw : w ∈ K)
    (he : ∀ j, (model (d.readings z)).chance j = (model (d.readings w)).chance j) :
    z = w := by
  have h := model_inj (d.readings_branch hz) (d.readings_branch hw) he
  refine d.separates z hz w hw ?_
  intro a ha
  exact response_sq d.pos (d.small z hz a ha) (d.small w hw a ha) (congrFun h ⟨a,ha⟩)

def code : Code Letter K where
  pred z := model (d.readings z)
  cont := model_cont d.readings d.readings_cont
  sep _ hz _ hw he := Or.inl (d.identify hz hw he)

theorem injective {z w : Point} (hz : z ∈ K) (hw : w ∈ K)
    (he : ∀ j, (d.code.pred z).chance j = (d.code.pred w).chance j) : z = w :=
  d.identify hz hw he

end Design

#print axioms responseAt
#print axioms Separates
#print axioms rectangle
#print axioms Setting
#print axioms setting_nonempty
#print axioms Letter
#print axioms responseAt_cont
#print axioms Design
#print axioms Design.separates
#print axioms Design.c
#print axioms Design.pos
#print axioms Design.small
#print axioms design
#print axioms Design.readings
#print axioms Design.readings_cont
#print axioms Design.readings_branch
#print axioms Design.identify
#print axioms Design.code
#print axioms Design.injective

end ADM.Gowdy.LocalCode
