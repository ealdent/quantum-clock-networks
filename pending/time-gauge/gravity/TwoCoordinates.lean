import TwoSigned

/-! # Independent signed coordinates and the normal constraint surface -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open Half (generator Low bump bump_pos)
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1000000

variable {u : Interaction} (r : Independent u) (x y : R) {a : L}

def rootPlus (x : R) := bump ((1/4:ℝ) • x)
def rootMinus (x : R) := bump (-((1/4:ℝ) • x))

theorem roots (x : R) : rootPlus x - rootMinus x = x := by
  apply eval_ext
  intro p
  simp only [rootPlus,rootMinus,bump,map_sub,map_add,map_pow,map_one,map_smul,map_neg,
    smul_eq_mul]
  ring

def coordinates (x y : R) (a : L) :=
  pairValue r (bump_pos ((1/4:ℝ) • x)) (bump_pos ((1/4:ℝ) • y)) a -
  pairValue r (bump_pos (-((1/4:ℝ) • x))) (bump_pos (-((1/4:ℝ) • y))) a

theorem allowed_eval : Consistent (Admits u) (coordinates r x y) :=
  difference_ok r _ _ _ _

theorem low_eval (h : Low a) : coordinates r x y a = 0 := by
  rw [coordinates,pair_low _ _ _ h,pair_low _ _ _ h,sub_zero]

theorem geo_eval {f : R} (e : ofLabel a = ofLabel (generator bare f)) :
    coordinates r x y a = avg (f*x) := by
  rw [coordinates,pair_geo _ _ _ e,pair_geo _ _ _ e,← map_sub,← mul_sub]
  change avg (f * (rootPlus x - rootMinus x)) = _
  rw [roots]

theorem matter_eval {f : R} (e : ofLabel a = ofLabel (generator u f)) :
    coordinates r x y a = avg (f*y) := by
  rw [coordinates,pair_matter _ _ _ e,pair_matter _ _ _ e,← map_sub,← mul_sub]
  change avg (f * (rootPlus y - rootMinus y)) = _
  rw [roots]

variable (c : ℝ)
def slice (c : ℝ) (p : Test u) : R → ℂ :=
  fun h => evalAt (allowed_eval r h (c • h)) p

theorem slice_start : slice r c (start (Admits u)) = 1 :=
  funext fun h => evalAt_seed (allowed_eval r h _)

theorem slice_add (p q : Test u) : slice r c (p+q) = slice r c p + slice r c q :=
  funext fun _ => map_add _ _ _

theorem slice_scale (d : ℂ) (p : Test u) : slice r c (d • p) = d • slice r c p :=
  funext fun _ => map_smul _ _ _

theorem slice_low (ha : Low a) (p : Test u) :
    slice r c (Weight.insert (low u ha) p) = 0 := by
  funext h
  rw [slice,eval_insert (allowed_eval r h (c • h)),low_eval _ _ _ ha,Complex.ofReal_zero,zero_mul]
  rfl

theorem slice_geo (ha : Admits u a) {f : R}
    (e : ofLabel a = ofLabel (generator bare f)) (p : Test u) :
    slice r c (Weight.insert ha p) = HalfFock.B f * slice r c p := by
  funext h
  rw [slice,eval_insert (allowed_eval r h (c • h)),geo_eval _ _ _ e]
  rfl

theorem slice_matter (ha : Admits u a) {f : R}
    (e : ofLabel a = ofLabel (generator u f)) (p : Test u) :
    slice r c (Weight.insert ha p) = (c:ℂ) • (HalfFock.B f * slice r c p) := by
  funext h
  rw [slice,eval_insert (allowed_eval r h (c • h)),matter_eval _ _ _ e,mul_smul_comm,map_smul,smul_eq_mul,
    Complex.ofReal_mul,mul_assoc]
  rfl

#print axioms allowed_eval
#print axioms low_eval
#print axioms geo_eval
#print axioms matter_eval
#print axioms slice_geo
#print axioms slice_matter
end ADM.Quantum.Two
