import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_LIP_IFT_SAME_HEIGHT_TIME_R3
import TOD6_HORIZON_ACTUAL_CORNER_SAME_NORMAL_MARGIN_AT_LIP_R2
import TOD2_WEDGE_ACTUAL_CONTINUED_GAP_LIP_READBACK_R4

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
local notation "X" => Y × ℝ
local notation "J" => ℝ × (X →L[ℝ] ℝ)

/-- On the actual common lip all values and vertical derivatives
of the continued gap are the originals, so the same selected
physical lip is smooth on a true neighborhood. -/
theorem horizon_corner_actual_smooth_side_jet_produces_true_smooth_lip
    (a u : Y → ℝ) (y : Y) (U : Set Y) (hU : IsOpen U) (hy : y ∈ U)
    (O S : Set X) (hO : IsOpen O) (hS : IsOpen S)
    (P Q : X → J) (f g : X → ℝ)
    (F G : X × J → X →L[ℝ] X →L[ℝ] ℝ)
    (hP : ContDiffOn ℝ ∞ P O) (hQ : ContDiffOn ℝ ∞ Q O)
    (hF : Continuous F) (hG : Continuous G)
    (hPRead : ∀ x ∈ S, P x = normOriginalWedgeFirstJet f x)
    (hQRead : ∀ x ∈ S, Q x = normOriginalWedgeFirstJet g x)
    (hFD : ∀ x ∈ S, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (fderiv ℝ f) x)
    (hGD : ∀ x ∈ S, DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (fderiv ℝ g) x)
    (hFH : ∀ x ∈ S, fderiv ℝ (fderiv ℝ f) x = F (x,normOriginalWedgeFirstJet f x))
    (hGH : ∀ x ∈ S, fderiv ℝ (fderiv ℝ g) x = G (x,normOriginalWedgeFirstJet g x))
    (hAC : ContinuousOn a U)
    (hFO : Continuous f) (hGO : Continuous g)
    (hTrace : ∀ t ∈ U, (t,a t) ∈ O ∩ closure S ∧ f (t,a t) = u t ∧ g (t,a t) = u t)
    (κ : ℝ) (hκ : 0 < κ)
    (hMargin : ∀ x ∈ S, κ ≤ fderiv ℝ f x (0,1)-fderiv ℝ g x (0,1)) :
    ContDiffAt ℝ ∞ a y ∧ ContDiffAt ℝ ∞ u y := by
  let x := (y,a y)
  have hX : x ∈ O ∩ closure S := (hTrace y hy).1
  have hPc := (hP x hX.1).contDiffAt (hO.mem_nhds hX.1)
  have hQc := (hQ x hX.1).contDiffAt (hO.mem_nhds hX.1)
  have hA₀ := (hAC y hy).continuousAt (hU.mem_nhds hy)
  have hEq : ∀ᶠ t in 𝓝 y, (P (t,a t)).1 = u t ∧ (Q (t,a t)).1 = u t := by
    filter_upwards [hU.mem_nhds hy] with t ht
    obtain ⟨hX,hf,hg⟩ := hTrace t ht
    have hP' := ((hP _ hX.1).contDiffAt (hO.mem_nhds hX.1)).continuousAt
    have hQ' := ((hQ _ hX.1).contDiffAt (hO.mem_nhds hX.1)).continuousAt
    exact ⟨(original_wedge_continued_jet_value_is_actual_at_lip S _ hX.2 P f hP' hFO.continuousAt
      (fun x hx=>congrArg Prod.fst (hPRead x hx))).trans hf,
      (original_wedge_continued_jet_value_is_actual_at_lip S _ hX.2 Q g hQ' hGO.continuousAt
      (fun x hx=>congrArg Prod.fst (hQRead x hx))).trans hg⟩
  have hG₀ : f x = g x := (hTrace y hy).2.1.trans (hTrace y hy).2.2.symm
  have hVert := (original_wedge_lip_gap_value_and_vertical_derivative y a O S hO hS P Q f g F G
    hP hQ hF hG hPRead hQRead hFD hGD hFH hGH hX.2 hX.1 hFO.continuousAt hGO.continuousAt hG₀).2
  have hBound := horizon_corner_same_written_normal_gap_margin_at_lip S x hX.2 P Q f g κ
    hPc.continuousAt hQc.continuousAt hPRead hQRead hMargin
  exact horizon_corner_original_lip_IFT_same_height_and_time a u y P Q hPc hQc hA₀ hEq κ hκ
    (hVert.symm ▸ hBound)

end
end EMClassification
#print axioms EMClassification.horizon_corner_actual_smooth_side_jet_produces_true_smooth_lip
