import RAY_ACTUAL_SPHERE_BOUNDARY
import DOC_ORIGINAL_STATIONARY_CHRONOLOGY
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Semicontinuity.Basic

/- Additional audit of the scope of Proposition 19.1. The first result uses
the actual domain, flow and chronology from the project. The remaining tests
concern its explicit ingoing RN example and are independent of the classification. -/
namespace EMClassification.C30RAudit
open Set
open scoped Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def rep (H : ClassificationInput (M:=M) (S:=S)) :=
  DInfinity H.g H.timeDirection H.flow H.selectedEnd.ι H.selectedEnd.R₀

theorem outside_le_rep (H : ClassificationInput (M:=M) (S:=S)) :
    H.outside ⊆ rep H := by
  apply DOC_mono H.g H.timeDirection H.flow
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,H.beyond_original_radius.trans hx,rfl⟩

theorem rep_eq_of_communicates (H : ClassificationInput (M:=M) (S:=S))
    (communicates : ∀ p ∈ rep H, ∀ q ∈ rep H, ∃ c : ℝ,
      Chronological H.g H.timeDirection p (H.flow.eval c q)) :
    rep H = H.outside := by
  apply Set.Subset.antisymm _ (outside_le_rep H)
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  let q := H.selectedEnd.ι x
  have tail : q ∈ endTail H.selectedEnd.ι H.R := ⟨x,hx,rfl⟩
  have hq : q ∈ rep H := outside_le_rep H (H.saturation_inside ⟨0,q,tail,H.flow.zero q⟩)
  intro p hp
  obtain ⟨c,hc⟩ := communicates p hp q hq
  obtain ⟨b,hb⟩ := communicates q hq p hp
  have h := H.stationary_chronological (-b) hb
  rw [← H.flow.add, neg_add_cancel, H.flow.zero] at h
  exact ⟨⟨_,⟨c,q,tail,rfl⟩,hc⟩,⟨_,⟨-b,q,tail,rfl⟩,h⟩⟩

namespace RN
def f (r : ℝ) := (r-1)*(r-2)/r^2
def P (r : ℝ) := f r/(2-f r)
def cone (r z : ℝ) : Prop := (1+z)*((2-f r)*z-f r) ≤ 0
lemma f_upper {r : ℝ} (hr : 3/4 < r) : f r < 1 := by
  have pos : 0 < r := by linarith
  unfold f
  apply (div_lt_iff₀ (sq_pos_of_pos pos)).mpr
  nlinarith

lemma cone_bounds {r z : ℝ} (hr : 3/4 < r) (h : cone r z) : -1 ≤ z ∧ z ≤ P r := by
  have hf := f_upper hr
  have den : 0 < 2-f r := by linarith
  unfold cone at h
  have left : -1 ≤ z := by
    by_contra! hz
    have a : 1+z < 0 := by linarith
    have b : (2-f r)*z-f r < 0 := by linarith only [mul_lt_mul_of_pos_left hz den]
    exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg a b)
  refine ⟨left, ?_⟩
  unfold P
  apply (le_div_iff₀ den).mpr
  by_contra! high
  have l : 0 < 1+z := by
    by_contra! low
    have eq : z = -1 := by linarith
    rw [eq] at high
    linarith
  exact (not_lt_of_ge h) (mul_pos l (by linarith))

lemma P_bound {a r : ℝ} (ha : a=1 ∨ a=2) (hr : a < r) : P r ≤ r-a := by
  have h1 : 3/4 < r := by rcases ha with h|h <;> linarith
  have h2 := f_upper h1
  have h3 : f r ≤ r-a := by
    unfold f
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0<r))).mpr
    rcases ha with rfl | rfl
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hr.le)
        (show 0 ≤ r^2-(r-2) by nlinarith [sq_nonneg (r-1)])]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hr.le)
        (show 0 ≤ r^2-(r-1) by nlinarith [sq_nonneg (r-1)])]
  exact (div_le_iff₀ (by linarith : 0<2-f r)).mpr
    (h3.trans (le_mul_of_one_le_right (sub_nonneg.mpr hr.le) (by linarith)))

/-- A differentiable core, with only continuity at its two endpoints.
Cut at the last point at or below the root. From that point on exp(-t)(r-a)
is nonincreasing. This only needs the speed estimate on the outer side. -/
theorem cannot_cross_out {a x y : ℝ} (ha : a=1 ∨ a=2) (hxy : x≤y)
    {r z : ℝ → ℝ} (hc : ContinuousOn r (Icc x y))
    (h : ∀ t ∈ Ioo x y, HasDerivAt r (z t) t ∧ cone (r t) (z t))
    (start : r x ≤ a) : r y ≤ a := by
  by_contra! endUp
  let K := Icc x y ∩ r ⁻¹' Iic a
  have hK : IsCompact K := hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc a
  have ne : K.Nonempty := ⟨x,⟨le_rfl,hxy⟩,start⟩
  obtain ⟨u,hu,hmax⟩ := hK.exists_isMaxOn ne (continuous_id.continuousOn)
  have ux : x ≤ u := hu.1.1
  have uy : u ≤ y := hu.1.2
  have below : r u ≤ a := hu.2
  let w := fun t => Real.exp (-t) * (r t-a)
  have hd (t : ℝ) (ht : t ∈ interior (Icc u y)) :
      HasDerivAt w (Real.exp (-t) * (z t - (r t-a))) t ∧
      Real.exp (-t) * (z t - (r t-a)) ≤ 0 := by
    rw [interior_Icc] at ht
    have xt := ux.trans_lt ht.1
    obtain ⟨dh,vh⟩ := h t ⟨xt,ht.2⟩
    have pos : a < r t := by
      by_contra! ht'
      have stop : t ≤ u := hmax (show t ∈ K from ⟨⟨xt.le,ht.2.le⟩,ht'⟩)
      exact (not_le_of_gt ht.1) stop
    have r0 : 3/4 < r t := by rcases ha with h|h <;> linarith
    constructor
    · have hw := ((hasDerivAt_id' t).neg.exp).mul (dh.sub_const a)
      convert hw using 1
      simp only [Pi.neg_apply]
      ring
    · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr ((cone_bounds r0 vh).2.trans (P_bound ha pos)))
  have hw : ContinuousOn w (Icc u y) :=
    (Real.continuous_exp.comp continuous_id.neg).continuousOn.mul
      ((hc.mono (Icc_subset_Icc_left ux)).sub continuousOn_const)
  have anti : AntitoneOn w (Icc u y) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hw
    (fun t ht => (hd t ht).1.differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).1.deriv.symm ▸ (hd t ht).2)
  have hwu : w u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr below)
  have hwy : 0 < w y := mul_pos (Real.exp_pos _) (sub_pos.mpr endUp)
  exact (not_le_of_gt hwy) ((anti ⟨le_rfl,uy⟩ ⟨uy,le_rfl⟩ uy).trans hwu)

theorem cauchy_rate {a t r z : ℝ} (ha : a=1 ∨ a=2) (hr : a < r) (h : cone r z)
    {R : ℝ → ℝ} (hR : HasDerivAt R z t) (ht : R t = r) :
    1/2 ≤ deriv (fun x => x - Real.log (R x-a)/2) t := by
  have pos : 0 < R t-a := by rw [ht]; exact sub_pos.mpr hr
  have h0 : 3/4 < r := by rcases ha with h|h <;> linarith
  have high := (cone_bounds h0 h).2.trans (P_bound ha hr)
  have d := (hasDerivAt_id' t).sub (((hR.sub_const a).log pos.ne').div_const 2)
  change 1/2 ≤ deriv ((fun x : ℝ => x) - fun x => Real.log (R x - a)/2) t
  rw [d.deriv]
  have hz : z/(R t-a) ≤ 1 := (div_le_one pos).mpr (ht.symm ▸ high)
  linarith

theorem strict_witness :
    (1:ℝ)<3/2 ∧ (3:ℝ)/2<2 ∧ f (3/2)*(-128/((3:ℝ)/2)^9)^2 < 0 ∧
    ((3:ℝ)/2)^4 - ((3:ℝ)/2)^2 * 2 - 0^2 = 9/16 := by
  norm_num [f]

end RN
#print axioms rep_eq_of_communicates
#print axioms RN.cannot_cross_out
#print axioms RN.cauchy_rate
#print axioms RN.strict_witness
end
end EMClassification.C30RAudit
