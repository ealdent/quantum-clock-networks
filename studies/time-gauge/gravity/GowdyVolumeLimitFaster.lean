import GowdyVolumeLimitStrips
import GowdyVolumeFront

/-! # The wave contribution survives as a strictly detectable excess over translation -/
noncomputable section
namespace ADM.Gowdy.VolumeLimit
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory VolumeSharp VolumePack VolumeFlow
open ArealFourier (fourier)
open scoped ENNReal
variable {D a b c d h ε : ℝ} {f g : Plane → ℝ} {F : ℕ → Plane → ℝ}

open History VolumeProp VolumeEscape

def Faster (f : Plane → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∃ d : ℝ, 0 < d ∧ ∀ c : ℝ,
    f (b,c+(3/4+d)*(b-a)) ≤ f (a,c)

theorem faster {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    {u : Filter ι} [u.NeBot] {A : ∀ i, Model (E i)} {X : ∀ i, Kin (E i)} {s : ι → ℝ}
    (hs : Tendsto s u atTop) (hx : ∀ᶠ i in u, OnInterval (s i) (X i))
    (hn : ∀ᶠ i in u, ‖X i‖ = 1) (hg : Grows u s A)
    (ht : ∀ p, Tendsto (fun i => law (A i) (X i) p) u (𝓝 (f p))) :
    Faster f := by
  intro a b hab
  exact VolumeFront.strict_cone (F := fun t c => f (t,c)) hab hs hx hn hg
    (fun t c => ht (t,c))

theorem proper_shift {Q : ℝ → ℝ} (hQ : Distribution Q) (hd : 0 < d) :
    ∃ c, Q (c-d) < Q c := by
  by_contra! h
  have h₁ (x : ℝ) : Q (x+d) ≤ Q x := by simpa only [add_sub_cancel_right] using h (x+d)
  obtain ⟨x,hx⟩ := (hQ.bot.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).exists
  have h₂ (n : ℕ) : Q (x+n*d) ≤ Q x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact (h₁ _).trans ih
  obtain ⟨r,hr⟩ := (hQ.top.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)).exists
  obtain ⟨n,hn⟩ := exists_nat_gt ((r-x)/d)
  have hh := (div_lt_iff₀ hd).mp hn
  exact hr.not_ge (((hQ.mono (show r ≤ x+n*d by linarith only [hh])).trans
    (h₂ n)).trans hx.le)

theorem distinct (hD : 0 ≤ D) (hf : Profile D f) (hs : Faster f) (hab : a < b) :
    ∃ c : ℝ, f (b,c+3/4*(b-a)) < f (a,c) := by
  obtain ⟨d,hd,h⟩ := hs a b hab
  obtain ⟨c,hc⟩ := proper_shift (volume_dist hf hD a) (mul_pos hd (sub_pos.mpr hab))
  exact ⟨c,(show f (b,c+3/4*(b-a)) ≤ f (a,c-d*(b-a)) from by
    simpa only [show c-d*(b-a)+(3/4+d)*(b-a) = c+3/4*(b-a) by ring] using
      h (c-d*(b-a))).trans_lt hc⟩

#print axioms Faster
#print axioms faster
#print axioms proper_shift
#print axioms distinct

end ADM.Gowdy.VolumeLimit
