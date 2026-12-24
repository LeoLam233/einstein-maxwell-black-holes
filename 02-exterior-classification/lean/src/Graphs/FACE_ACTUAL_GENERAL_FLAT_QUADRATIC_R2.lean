import TOD4_GRAPH_FACE_ACTUAL_AXIS_WORD_LEIBNIZ_R3
import TOD4_GRAPH_FACE_ACTUAL_GENERAL_ANGULAR_WORD_R2
import TOD4_GRAPH_FACE_ACTUAL_FLAT_RADIAL_PRICE_R3
import TOD4_GRAPH_FACE_ACTUAL_NORMAL_BALL_BUFFER

/-! The angular derivatives cost only radial powers and the same
smooth defect pays arbitrarily many. Thus every actual product
derivative has a uniform quadratic zero on a compact axis-centered
physical ball, even before one differentiates across the axis. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1400000 in
theorem actualFace_general_flat_switch_each_true_word_quadratic
    (χ : SpaceTimeModel→ℝ)
    (project : ∀ x,χ (actualFaceNormalProjection x)=χ x)
    (scaleχ : ∀ r:ℝ,0<r→∀ x,χ (r • x)=χ x)
    (smoothχ : ContDiffOn ℝ ∞ χ actualFacePositiveNormalSet)
    (f : SpaceTimeModel→ℝ) (O : Opens SpaceTimeModel) (p : SpaceTimeModel) (R : ℝ)
    (hp : actualGraphNormalRadius p=0) (ko : closedBall p R⊆O)
    (h : ContDiffOn ℝ ∞ f O)
    (flat : ∀ x∈closedBall p R,actualGraphNormalRadius x=0→∀ I : List Ix4,
      actualFaceAxisWord actualFaceAmbientAxis I f x=0) :
    ∀ I : List Ix4,∃ C≥0,∀ x∈closedBall p R,0<actualGraphNormalRadius x→
      |actualFaceAxisWord actualFaceAmbientAxis I (fun y=>χ y*f y) x|
        ≤C*(actualGraphNormalRadius x)^2 := by
  classical
  let K := closedBall p R
  let U := O ⊓ actualFacePositiveNormalSet
  have hχ : ContDiffOn ℝ ∞ χ U :=
    smoothχ.mono (fun _ hx=>hx.2)
  have hf : ContDiffOn ℝ ∞ f U := h.mono (fun _ hx=>hx.1)
  have F := actualFace_same_flat_field_all_radial_prices f O K (isCompact_closedBall _ _)
    (convex_closedBall _ _) ko (actualFaceTangentialProjection_retains_axis_centered_ball p R hp) h flat
  choose A A₀ HA using actualFaceGeneralAngularWord_uniform_radial_price χ project scaleχ smoothχ
  choose B B₀ HB using F
  let M := fun (p : List Ix4×List Ix4)=>A p.1*B (p.1.length+2) p.2
  have Mp (p : List Ix4×List Ix4) : 0≤M p := mul_nonneg (A₀ _) (B₀ _ _)
  have P₀ (P : List (List Ix4×List Ix4)) : 0≤(P.map M).sum := by
    induction P with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_nonneg (Mp p) ih
  intro I
  let P := actualFaceLeibnizSplits I
  refine ⟨(P.map M).sum,P₀ P,?_⟩
  intro x hx hr
  let r := actualGraphNormalRadius x
  let J := fun (p : List Ix4×List Ix4) =>
    actualFaceGeneralAngularWord χ p.1 x*actualFaceAxisWord actualFaceAmbientAxis p.2 f x
  have xU : x∈U := ⟨ko hx,hr⟩
  have read := actualFace_axisWord_true_Leibniz actualFaceAmbientAxis χ f I U hχ hf xU
  have R (p : List Ix4×List Ix4) : |J p|≤M p*r^2 := by
    unfold J
    rw [abs_mul]
    have D := mul_le_mul (HA p.1 x hr) (HB (p.1.length+2) p.2 x hx) (abs_nonneg _)
      (div_nonneg (A₀ _) (pow_nonneg hr.le _))
    refine D.trans_eq ?_
    show (A p.1/r^p.1.length)*(B (p.1.length+2) p.2*r^(p.1.length+2))=M p*r^2
    unfold M
    rw [pow_add]
    have r₀ : r≠0 := hr.ne'
    field_simp [pow_ne_zero _ r₀]
  have S (T : List (List Ix4×List Ix4)) : |(T.map J).sum|≤(T.map M).sum*r^2 := by
    induction T with
    | nil => simp
    | cons p T ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_mul]
      exact (abs_add_le _ _).trans (add_le_add (R p) ih)
  have q := S P
  change |(P.map J).sum|≤(P.map M).sum*r^2 at q
  change |actualFaceAxisWord actualFaceAmbientAxis I (fun y=>χ y*f y) x|
    ≤(P.map M).sum*r^2
  rw [read]
  exact q

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFace_general_flat_switch_each_true_word_quadratic
