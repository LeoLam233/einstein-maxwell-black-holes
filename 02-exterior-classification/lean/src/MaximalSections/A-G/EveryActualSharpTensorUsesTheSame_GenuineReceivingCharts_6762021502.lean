import C30RTod5TheSameOriginalADMPathPairCanBeReadInEveryRealChartOfItsPhysicalDoubleR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {B I J : Type*} [TopologicalSpace B] {d : B → ℝ}
variable (C : ActualPhysicalDoubleChartCover d I SpaceModel)
variable {S : Set ℝ} (W : ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)

set_option maxHeartbeats 0 in
/-- The actual tensor of the glued sharp family evaluates a genuine
time-and-space tangent pair independently of the receiving chart,
including the charts through the two switch circles. -/
theorem c30rTod5_the_same_actual_sharp_directional_pair_is_intrinsic_across_every_genuine_filling_transition :
    let X := ActualFillingDouble d
    let _ : ChartedSpace SpaceModel X := C.sameChartedSpace d
    ∀ (s : ℝ), s ∈ S → ∀ (p : X) (i k : I),
      p ∈ (C.chart i).source → p ∈ (C.chart k).source → ∀ (u v : ℝ×SpaceModel),
      let Jp := mfderiv CutModel (𝓘(ℝ,SpaceModel)) (C.chart i) p
      let K := mfderiv CutModel (𝓘(ℝ,SpaceModel)) (C.chart k) p
      actualFillingPair4 (W.actualTensor s i (C.chart i p))
        (actualAxisRepack.symm (u.1,Jp u.2)) (actualAxisRepack.symm (v.1,Jp v.2)) =
      actualFillingPair4 (W.actualTensor s k (C.chart k p))
        (actualAxisRepack.symm (u.1,K u.2)) (actualAxisRepack.symm (v.1,K v.2)) := by
  intro X inst s hs p i k Pi P u v Jp K
  letI : ChartedSpace SpaceModel X := inst
  letI : IsManifold CutModel ∞ X := C.sameDoubleIsManifold d
  let x := C.chart i p
  let R := C.trueTransition i k
  let T := fderiv ℝ R x
  have S' : x∈C.trueTransitionDomain i k := (C.true_transition_reads_the_same_point i k p Pi P).1
  have maxi : C.chart i∈IsManifold.maximalAtlas CutModel ∞ X :=
    IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨i,rfl⟩
  have M : MDifferentiableAt CutModel (𝓘(ℝ,SpaceModel)) (C.chart i) p :=
    (contMDiffAt_of_mem_maximalAtlas maxi Pi).mdifferentiableAt (by simp)
  have C' : DifferentiableAt ℝ R x :=
    ((C.true_transition_smooth i k).contDiffAt
      ((C.true_transition_domain_open i k).mem_nhds S')).differentiableAt (by simp)
  have Q : (C.chart k : X→SpaceModel)=ᶠ[𝓝 p] (R∘C.chart i) := by
    filter_upwards [((C.chart i).open_source.inter (C.chart k).open_source).mem_nhds ⟨Pi,P⟩] with q H
    exact (C.true_transition_reads_the_same_point i k q H.1 H.2).2.symm
  have KJ : K=T.comp Jp := by
    have q₀ : mfderiv CutModel (𝓘(ℝ,SpaceModel)) (C.chart k) p=
        mfderiv CutModel (𝓘(ℝ,SpaceModel)) (R∘C.chart i) p := by
      have eq := Q.mfderiv_eq (I:=CutModel) (I':=𝓘(ℝ,SpaceModel))
      apply ContinuousLinearMap.ext
      intro v
      exact DFunLike.congr_fun eq v
    have rD : MDifferentiableAt (𝓘(ℝ,SpaceModel)) (𝓘(ℝ,SpaceModel)) R (C.chart i p) :=
      C'.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    have q₁ := mfderiv_comp p rD M
    rw [mfderiv_eq_fderiv] at q₁
    exact q₀.trans q₁
  let E := actualFillingStationaryBlock (actualSpatialTransferMatrix T)
  have tr : actualSpatialJacobian (fun y=>C.chart k ((C.chart i).symm y)) (C.chart i p)=
      actualSpatialTransferMatrix T := by
    unfold actualSpatialJacobian
    rfl
  have Cong : W.actualTensor s i x=E.transpose*W.actualTensor s k (C.chart k p)*E := by
    have G := W.glued_covariance hs i k p ⟨Pi,P⟩
    let E' := actualFillingStationaryBlock
      (actualSpatialJacobian (fun y=>C.chart k ((C.chart i).symm y)) (C.chart i p))
    change W.actualTensor s i x=E'.transpose*W.actualTensor s k (C.chart k p)*E' at G
    rwa [show E'=E from congrArg actualFillingStationaryBlock tr] at G
  have action (b : ℝ) (v : SpaceModel) :
      actualFillingHeightMatrixApply E (actualAxisRepack.symm (b,Jp v))=
        actualAxisRepack.symm (b,K v) := by
    apply actualAxisRepack.injective
    rw [c30rTod5_true_stationary_matrix_keeps_time_and_moves_only_the_native_spatial_columns T,
      ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,KJ]
    rfl
  rw [Cong,actualFilling_matrix_pair_same_congruence]
  exact congrArg₂ (actualFillingPair4 (W.actualTensor s k (C.chart k p)))
    (action u.1 u.2) (action v.1 v.2)

/-- A choice of receiving chart for notation only. This reading is
unrelated to a choice of a maximal graph or a new material chart. -/
def c30rTod5ActualSharpSignedPathPair (s : ℝ) (p : ActualFillingDouble d)
    (u v : ℝ×SpaceModel) : ℝ := by
  letI : ChartedSpace SpaceModel (ActualFillingDouble d) := C.sameChartedSpace d
  let i := C.index d p
  let D := mfderiv CutModel (𝓘(ℝ,SpaceModel)) (C.chart i) p
  exact actualFillingPair4 (W.actualTensor s i (C.chart i p))
    (actualAxisRepack.symm (u.1,D u.2)) (actualAxisRepack.symm (v.1,D v.2))

theorem c30rTod5_the_intrinsic_sharp_path_pair_reads_any_actual_material_chart
    (s : ℝ) (hs : s ∈ S) (p : ActualFillingDouble d) (k : I) (P : p ∈ (C.chart k).source)
    (u v : ℝ×SpaceModel) :
    let _ : ChartedSpace SpaceModel (ActualFillingDouble d) := C.sameChartedSpace d
    let K := mfderiv CutModel (𝓘(ℝ,SpaceModel)) (C.chart k) p
    c30rTod5ActualSharpSignedPathPair C W s p u v =
      actualFillingPair4 (W.actualTensor s k (C.chart k p))
        (actualAxisRepack.symm (u.1,K u.2)) (actualAxisRepack.symm (v.1,K v.2)) := by
  exact c30rTod5_the_same_actual_sharp_directional_pair_is_intrinsic_across_every_genuine_filling_transition
    C W s hs p (C.index d p) k (Classical.choose_spec (C.cover p)) P u v

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_sharp_directional_pair_is_intrinsic_across_every_genuine_filling_transition
#print axioms EMClassification.Tod4.c30rTod5_the_intrinsic_sharp_path_pair_reads_any_actual_material_chart
