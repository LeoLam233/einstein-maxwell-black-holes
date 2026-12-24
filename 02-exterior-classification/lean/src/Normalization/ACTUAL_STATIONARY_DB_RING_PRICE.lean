import TOD2_NORM_WEIGHTED_FINITE_AFFINE_JETS_R2
import Mathlib.Tactic.Ring

/-! First and second ordinary original shift derivatives give
the actual db and its vertical derivative. The estimates do
not differentiate the graph of the transverse plane twice. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators ContDiff
noncomputable section
set_option maxRecDepth 4350
set_option maxHeartbeats 2350000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

def normStationaryActualShiftCurl (b : E→Ix3→ℝ) (x : E) (i j : Ix3) : ℝ :=
  D (fun y=>b y j) (endUnitAxis i) x-D (fun y=>b y i) (endUnitAxis j) x

theorem norm_actual_shift_curl_first_ordinary_prices
    (b : E→Ix3→ℝ) (x : E) (c : Ix3→ℝ) (W₀ W₁ W₂ : ℝ)
    (h : ∀i:Ix3,NormWeightedCartesianJet (fun y=>b y i) (c i) x W₀ W₁ W₂)
    (i j : Ix3) :
    ContDiffAt ℝ 1 (fun y=>normStationaryActualShiftCurl b y i j) x ∧
      |normStationaryActualShiftCurl b x i j|≤2*W₁ ∧
      ∀k:Ix3,|D (fun y=>normStationaryActualShiftCurl b y i j) (endUnitAxis k) x|≤2*W₂ := by
  let f := D (fun y=>b y j) (endUnitAxis i)
  let g := D (fun y=>b y i) (endUnitAxis j)
  have df : ContDiffAt ℝ 1 f x :=
    (((h j).reg.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const)
  have dg : ContDiffAt ℝ 1 g x :=
    (((h i).reg.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const)
  have triangle (a b C:ℝ) (p:|a|≤C) (q:|b|≤C) : |a-b|≤2*C := by
    have H := abs_add_le a (-b)
    rw [←sub_eq_add_neg,abs_neg] at H
    linarith only [H,p,q]
  refine ⟨df.sub dg,triangle _ _ _ ((h j).first i) ((h i).first j),?_⟩
  intro k
  let u := endUnitAxis k
  change |fderiv ℝ (f-g) x u|≤2*W₂
  rw [fderiv_sub (df.differentiableAt (by decide)) (dg.differentiableAt (by decide))]
  exact triangle _ _ _ ((h j).second i k) ((h i).second j k)

end
end EMClassification
#print axioms EMClassification.norm_actual_shift_curl_first_ordinary_prices
