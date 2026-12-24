import TOD4_TOD5_S1_ACTUAL_EACH_ACTUALLY_SELECTED_CORNER_LABEL_HAS_TWO_TRUE_SIGNED_CONSTRAINTS_SMOOTH_IN_THE_SAME_OPEN_ROOM
import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_NORMALIZED_CORNER_BOX_HAS_ITS_OWN_REGULAR_CLOSED_VISIBLE_SCREEN_AND_EXACT_INTERVAL
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_AFFINE_NULL_HEIGHT_IS_STRICTLY_INCREASING_IN_ANY_TRUE_FUTURE_TEMPORAL_VERTICAL
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_CENTER_NULL_NORMALS_R2
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SPATIAL_READBACK_R3

open Set Filter Function Topology Metric ContinuousLinearMap
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 4200000 in
/-- Read the true chosen corner side of the exact original label
in an arbitrary genuine new temporal product with invertible
physical derivative and original future timelike time column.
Both endpoints, the nonzero signed gap and the closed visible
one-sided base come from this same physical corner. -/
theorem ClassificationInput.actualS1_original_selected_corner_has_its_own_visible_base_and_true_heights_in_any_future_temporal_product
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hP : l.point∈H.HplusClosed) (hM : l.point∈H.HminusClosed)
    (e : SpaceModel×ℝ→SpaceTimeModel) (p : SpaceModel) (a : ℝ) :
    let q := (p,a)
    let m := l.point
    let E := extChartAt STModel m
    let z := E m
    e q=z → (∀ᶠ w in 𝓝 q,ContDiffAt ℝ ∞ e w) →
    Surjective (fderiv ℝ e q) →
    ChartTimelike (coordTensor H.g m) (writtenTime H.timeDirection m) z (fderiv ℝ e q (0,1)) →
    ∃ side : Set M,IsOpen side∧side⊆H.outside∧l.germ=𝓝[side] m∧
      ∃ (lo hi : SpaceModel→ℝ) (r ρ : ℝ),
        let I := Ioo (a-ρ) (a+ρ)
        lo p=a∧hi p=a∧0<r∧0<ρ∧
        ContDiffOn ℝ ∞ lo (ball p r)∧ContDiffOn ℝ ∞ hi (ball p r)∧
        (∀ y∈ball p r,fderiv ℝ (hi-lo) y≠0) ∧
        ∀ y∈ball p r,lo y∈I∧hi y∈I∧
          (∀ t∈I,E.symm (e (y,t))∈side↔lo y<t∧t<hi y)∧
          (y∈closure {x : SpaceModel | x∈ball p r∧∃ t∈I,E.symm (e (x,t))∈side} ↔ lo y≤hi y) := by
  intro q m E z eq S_e sur future
  obtain ⟨D,old,side,f,g,So,_,SD,SL,f0,g0,fS,gS,fgN,df,dg,read⟩ :=
    H.actualS1_selected_corner_label_owns_both_smooth_physical_constraints_on_the_same_open_room l hP hM
  let G := coordTensor H.g m
  let V := writtenTime H.timeDirection m
  let W := D.frame (1,0)
  let A := D.lowerLipCovector
  let B := D.upperLipCovector
  have ms : m∈E.source := mem_extChartAt_source m
  have Z : z∈E.target := E.map_source ms
  obtain ⟨B1,A1,gap,Bn,An⟩ := D.same_box_center_actual_normal_data
  obtain ⟨⟨_,Uj⟩,⟨_,Lj⟩⟩ := D.same_box_center_continuations_have_original_first_jet
  have dF : fderiv ℝ f z=A := by rw [df,Lj]; rfl
  have dG : fderiv ℝ g z = -B := by rw [dg,Uj]; rfl
  have Vz : V z=chartForward m m (H.timeDirection m) := by
    change chartForward m (E.symm (E m)) (H.timeDirection (E.symm (E m)))=_
    rw [E.left_inv ms]
  have Wtim : ChartTimelike G V z W := by
    constructor
    · rw [chartB_read_at_source H.g m m ms]
      exact old.1
    · rw [Vz,chartB_read_at_source H.g m m ms,chartBackward_forward m m ms]
      exact old.2
  have ind : ¬∃ c : ℝ,B=c•A := by
    rintro ⟨c,Hc⟩
    have HW := congrArg (fun K : SpaceTimeModel→L[ℝ]ℝ=>K W) Hc
    change B W=c*A W at HW
    change B W=1 at B1
    change A W=1 at A1
    rw [B1,A1,mul_one] at HW
    have E' : B=A := by simpa only [←HW,one_smul] using Hc
    exact (ne_of_lt gap) (congrArg (fun K : SpaceTimeModel→L[ℝ]ℝ=>K (D.frame (0,D.axis))) E')
  let F := f∘e
  let P := (-g)∘e
  have Se := S_e.self_of_nhds
  have Ee : Tendsto e (𝓝 q) (𝓝 z) := by
    rw [←eq]
    exact Se.continuousAt.tendsto
  have F_j : HasFDerivAt F (A.comp (fderiv ℝ e q)) q := by
    have F' := fS.differentiableAt (by simp) |>.hasFDerivAt
    rw [dF] at F'
    have F'' : HasFDerivAt f A (e q) := eq.symm ▸ F'
    exact F''.comp q (Se.differentiableAt (by simp)).hasFDerivAt
  have P_j : HasFDerivAt P (B.comp (fderiv ℝ e q)) q := by
    have P' := (gS.differentiableAt (by simp)).hasFDerivAt.neg
    rw [dG,neg_neg] at P'
    have P'' : HasFDerivAt (-g) B (e q) := eq.symm ▸ P'
    exact P''.comp q (Se.differentiableAt (by simp)).hasFDerivAt
  have FS_at : ContDiffAt ℝ ∞ f (e q) := by rw [eq]; exact fS
  have PS_at : ContDiffAt ℝ ∞ (-g) (e q) := by rw [eq]; exact gS.neg
  have FS : ContDiffAt ℝ ∞ F q := FS_at.comp q Se
  have PS : ContDiffAt ℝ ∞ P q := PS_at.comp q Se
  have room : ∀ᶠ w in 𝓝 q,ContDiffAt ℝ ∞ F w ∧ ContDiffAt ℝ ∞ P w := by
    filter_upwards [S_e,Ee.eventually fgN] with w hW hG
    exact ⟨hG.1.comp w hW,hG.2.neg.comp w hW⟩
  have fP : 0<fderiv ℝ F q (0,1) := by
    rw [F_j.fderiv,ContinuousLinearMap.comp_apply]
    have O := H.actualS1_original_null_height_conormal_is_strictly_positive_on_every_true_future_vertical
      m D.frame D.lowerSpatialContinuation 0 z Z Wtim
    rw [Lj] at O
    exact O An _ future
  have gP : 0<fderiv ℝ P q (0,1) := by
    rw [P_j.fderiv,ContinuousLinearMap.comp_apply]
    have O := H.actualS1_original_null_height_conormal_is_strictly_positive_on_every_true_future_vertical
      m D.frame D.upperSpatialContinuation 0 z Z Wtim
    rw [Uj] at O
    exact O Bn _ future
  have iP : ¬∃ c : ℝ,fderiv ℝ P q=c•fderiv ℝ F q := by
    rw [P_j.fderiv,F_j.fderiv]
    exact actualS1_original_two_independent_covectors_stay_nonproportional_in_a_true_coordinate_change A B _ sur ind
  have Eec : Tendsto (E.symm∘e) (𝓝 q) (𝓝 m) := by
    have C : ContinuousAt E.symm z :=
      (continuousOn_extChartAt_symm m).continuousAt ((isOpen_extChartAt_target m).mem_nhds Z)
    have h := C.tendsto.comp Ee
    change Tendsto (E.symm∘e) (𝓝 q) (𝓝 (E.symm (E m))) at h
    rwa [E.left_inv ms] at h
  let T := (E.symm∘e) ⁻¹' side
  have Tread : ∀ᶠ w in 𝓝 q,w∈T ↔ 0<F w∧P w<0 := by
    filter_upwards [Eec.eventually read,Ee.eventually ((isOpen_extChartAt_target m).eventually_mem Z)] with w W Z'
    change E.symm (e w)∈side↔0<f (e w)∧ -(g (e w))<0
    change E.symm (e w)∈side↔0<f (E (E.symm (e w)))∧0<g (E (E.symm (e w))) at W
    rw [E.right_inv Z'] at W
    rwa [neg_lt_zero]
  refine ⟨side,So,SD,SL,?_⟩
  exact actualS1_own_true_corner_two_face_interval_and_regular_relative_closed_visible_screen
    T F P p a (by change f (e q)=0; rw [eq,f0]) (by change -(g (e q))=0; rw [eq,g0,neg_zero])
    FS PS (room.mono fun _ h=>h.1) (room.mono fun _ h=>h.2) fP gP iP Tread

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_selected_corner_has_its_own_visible_base_and_true_heights_in_any_future_temporal_product
