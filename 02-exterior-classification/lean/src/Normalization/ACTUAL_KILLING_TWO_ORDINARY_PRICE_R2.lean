import TOD2_NORM_ACTUAL_STATIONARY_DB_RING_PRICE
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The physical original normalized stationary dT^flat has
time-space ∂f and spatial db. This computes the literal first
native words from the original common f,b jets. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

def normActualNormalizedKillingTwoOnCut (f:E→ℝ) (b:E→Ix3→ℝ)
    (x:E) : Matrix Ix4 Ix4 ℝ :=
  fun i j=>Fin.cases
    (Fin.cases 0 (fun k:Ix3=>D f (endUnitAxis k) x) j)
    (fun k:Ix3=>Fin.cases (-D f (endUnitAxis k) x)
      (fun l:Ix3=>normStationaryActualShiftCurl b x k l) j) i

theorem norm_actual_normalized_Killing_two_all_cut_words
    (f:E→ℝ) (b:E→Ix3→ℝ) (x:E) (c:Ix3→ℝ) (W₀ W₁ W₂:ℝ)
    (w1:0≤W₁) (w2:0≤W₂) (F:NormWeightedCartesianJet f 0 x W₀ W₁ W₂)
    (B:∀i:Ix3,NormWeightedCartesianJet (fun y=>b y i) (c i) x W₀ W₁ W₂)
    (i j:Ix4) :
    ContDiffAt ℝ 1 (fun y=>normActualNormalizedKillingTwoOnCut f b y i j) x ∧
      |normActualNormalizedKillingTwoOnCut f b x i j|≤2*W₁ ∧
      ∀k:Ix3,|D (fun y=>normActualNormalizedKillingTwoOnCut f b y i j) (endUnitAxis k) x|≤2*W₂ := by
  have fs (k:Ix3) : ContDiffAt ℝ 1 (D f (endUnitAxis k)) x :=
    (F.reg.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const
  have cost (k:Ix3) : |D f (endUnitAxis k) x|≤2*W₁ :=
    (F.first k).trans (by linarith only [w1])
  have costD (i k:Ix3) : |D (D f (endUnitAxis i)) (endUnitAxis k) x|≤2*W₂ :=
    (F.second i k).trans (by linarith only [w2])
  refine Fin.cases ?_ (fun a=>?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · change ContDiffAt ℝ 1 (fun _ : E=>(0:ℝ)) x ∧ |(0:ℝ)|≤2*W₁ ∧
        ∀k:Ix3,|D (fun _ : E=>(0:ℝ)) (endUnitAxis k) x|≤2*W₂
      refine ⟨contDiffAt_const,by simpa using (mul_nonneg (by norm_num : (0:ℝ)≤2) w1),?_⟩
      intro k
      unfold normActualOrdinaryPartial
      simp [mul_nonneg (by norm_num : (0:ℝ)≤2) w2]
    · exact ⟨fs j',cost j',fun k=>costD j' k⟩
  · refine Fin.cases ?_ (fun j' => ?_) j
    · change ContDiffAt ℝ 1 (fun y=>-D f (endUnitAxis a) y) x ∧ |-(D f (endUnitAxis a) x)|≤2*W₁ ∧
        ∀k:Ix3,|D (fun y=>-D f (endUnitAxis a) y) (endUnitAxis k) x|≤2*W₂
      refine ⟨(fs a).neg,by rw [abs_neg];exact cost a,?_⟩
      intro k
      unfold normActualOrdinaryPartial
      rw [fderiv_fun_neg]
      change |-(fderiv ℝ (D f (endUnitAxis a)) x (endUnitAxis k))|≤_
      rw [abs_neg]
      exact costD a k
    · exact norm_actual_shift_curl_first_ordinary_prices b x c W₀ W₁ W₂ B a j'

end
end EMClassification
#print axioms EMClassification.norm_actual_normalized_Killing_two_all_cut_words
