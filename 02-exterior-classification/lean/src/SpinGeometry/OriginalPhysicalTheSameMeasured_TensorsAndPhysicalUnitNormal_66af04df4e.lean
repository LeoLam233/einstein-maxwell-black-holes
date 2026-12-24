import C30RTod6AnActualPositiveHalfMaximalGraphAtEitherPhysicalEndpointAndInEitherOriginalNullRulerPaysItsOwnSignedBoundaryPressureAndWeakEquationWithoutAnySuppliedSeamNormalForm
import C30RSeatSpin.OriginalPhysicalTheSameFiniteSignedLimitRoofAndItsOriginalTimeFlightSupplyTheActualGaussReflectionRoomR3
import integration_tod3.RestActualGraphNativeAdaptedLapse
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TRUE_TILTED_HEIGHT_NORMAL_IS_ORTHOGONAL_AND_ITS_PRESSURE_IS_THE_UNIT_PRICE_R2

/-! The measured closed physical chamber of the same finite limit already
contains the true original stationary tensor and the canonical zero tensor
in one common signed chart. Their evenness, their time signs, every positive
pullback slot and the real smooth roof normal are consumed without an
ambient identification of the two different physical metrics. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix TopologicalSpace
open Tod4 SpinEnd SpinClifford Recovery StationaryRicci StationaryTransform RestHarmonic ChartCovariance
open EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

private theorem trueFiniteMeasuredSameFourSlotPair(G:Cov2)(z:E)(hs:(G z).transpose=G z)(u v:E):
    chartB G z u v=actualFillingPair4 (G z) u v:=by
  rw [chartB_eval,actualFillingPair4]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  have swap:G z j i=G z i j:=congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i j) hs
  rw [swap];ring

private theorem trueFiniteMeasuredReflectionOfWrittenPair(G:Cov2)(even:actualGraphFaceMetricPull G=G)(z u v:E):
    chartB G (actualFaceReflectLinear z) (actualFaceReflectLinear u) (actualFaceReflectLinear v)=chartB G z u v:=by
  rw [chartB_eval,chartB_eval]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  have row:=congrArg (fun A:Cov2=>A z i j) even
  change actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*G (actualGraphSpacetimeFaceReflect z) i j=G z i j at row
  rw [←actualFaceReflectLinear_reads_same] at row
  rw [←row,actualFaceReflectLinear_slot,actualFaceReflectLinear_slot];ring

theorem c30rTod2_the_genuine_closed_finite_shape_already_pays_both_signed_gauss_tensors_and_their_exact_original_positive_spacetime_readings
    (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(μ ν:ℝ)(raw W:Opens E)
    (data:c30rTod6MeasuredClosedPhysicalChart g
      (fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) μ ν raw W):
    let C:=c30rTod6PhysicalNullRelabel μ ν
    let F:=X∘C
    let G:=fun s=>actualCoordinatePull C (g s)
    let B:=chartB (G 1)
    let A:=G 0
    ContDiffOn ℝ ∞ B (W:Set E) ∧
    (∀i j,ContDiffOn ℝ ∞ (fun z=>A z i j) (W:Set E)) ∧
    (∀z u v,B (actualFaceReflectLinear z) (actualFaceReflectLinear u) (actualFaceReflectLinear v)=B z u v) ∧
    actualGraphFaceMetricPull A=A ∧
    (∀z∈W,B z (eAxis 0) (eAxis 0)<0 ∧ chartB A z (eAxis 0) (eAxis 0)<0) ∧
    (∀z∈W,(A z).transpose=A z ∧ IsUnit (A z).det ∧
      ∃L:E≃L[ℝ]E,∀u v,chartB A z u v=graphMinkowskiPair (L u) (L v)) ∧
    (∀z∈W,0<C z 0→0<C z 1→ContMDiffAt STModel STModel ∞ X (C z) →
      ContMDiffAt STModel STModel ∞ F z ∧ ∀u v,
      B z u v=H.g (F z) (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v) ∧
      chartB A z u v=c30rGlobalSharpTensor Qe 0 (F z) (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v)):=by
  intro C F G B A
  have z0:(0:ℝ)∈Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  have z1:(1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
  have own(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(i j:Ix4):ContDiffOn ℝ ∞ (fun z:E=>G s z i j) (W:Set E):=by
    let a:=c30rTod6LiftAClosedPhysicalParameter s
    let w:=fun z:E=>(a,z)
    have ca:c30rTod6ClosedPhysicalClock a=s:=
      c30rTod6_the_actual_closed_deformation_parameter_has_a_continuous_exact_lift_through_one_smooth_open_real_clock.2.2.2 s hs
    have cc:ContDiff ℝ ∞ w:=contDiff_const.prodMk contDiff_id
    have comp:MapsTo w (W:Set E) (Prod.snd ⁻¹' (W:Set E)):=fun z hz=>hz
    have read:= (data.2.1 i j).comp cc.contDiffOn comp
    change ContDiffOn ℝ ∞ (fun z:E=>G (c30rTod6ClosedPhysicalClock a) z i j) (W:Set E) at read
    rwa [ca] at read
  have each0:=data.2.2 0 z0
  have each1:=data.2.2 1 z1
  have Bc:ContDiffOn ℝ ∞ B (W:Set E):=
    (c30rLead14_written_same_actual_LeviCivita_smooth (G 1) (W:Set E) W.isOpen (own 1 z1)
      (fun z hz=>(each1.2 z hz).1.ne)).1
  refine ⟨Bc,own 0 z0,trueFiniteMeasuredReflectionOfWrittenPair (G 1) each1.1,each0.1,?_,?_,?_⟩
  · intro z hz
    exact ⟨(chartB_axes (G 1) z 0 0).trans_lt (each1.2 z hz).2.1,
      (chartB_axes (G 0) z 0 0).trans_lt (each0.2 z hz).2.1⟩
  · intro z hz
    have r:=each0.2 z hz
    obtain ⟨L,e⟩:=r.2.2.2.2.1
    exact ⟨r.2.2.2.1,isUnit_iff_ne_zero.mpr r.1.ne,⟨L,fun u v=>(trueFiniteMeasuredSameFourSlotPair A z r.2.2.2.1 u v).trans (e u v)⟩⟩
  · intro z hz hp hq xs
    have cd:ContMDiffAt STModel STModel ∞ C z:=contMDiffAt_iff_contDiffAt.mpr C.contDiff.contDiffAt
    refine ⟨xs.comp z cd,?_⟩
    have fp(v:E):mfderiv STModel STModel F z v=mfderiv STModel STModel X (C z) (C v):=by
      have e:=mfderiv_comp_apply (I:=STModel) (I':=STModel) (I'':=STModel)
         z (xs.mdifferentiableAt (by simp)) (cd.mdifferentiableAt (by simp)) v
      rw [mfderiv_eq_fderiv,C.fderiv] at e
      exact e
    have all(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(u v:E):
        chartB (G s) z u v=c30rGlobalSharpTensor Qe s (F z) (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v):=by
      let R:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)
      have pt:G s z=actualCoordinatePull C R z:=(data.2.2 s hs).2 z hz |>.2.2.2.2.2 hp hq
      have slot:chartB (G s) z u v=chartB (actualCoordinatePull C R) z u v:=by simp only [chartB,pt]
      rw [slot,rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots C R z C.differentiableAt u v,C.fderiv,fp,fp]
      exact actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings
        (c30rGlobalSharpTensor Qe s) X (C z) (C u) (C v)
    intro u v
    have one:=all 1 z1 u v
    rw [c30rSharpIdentityAtOriginalParameter Qe] at one
    exact ⟨one,all 0 z0 u v⟩

theorem c30rTod2_the_actual_positive_pressure_of_the_same_signed_roof_pays_its_true_unit_sharp_normal_and_three_tangent_orthogonalities
    (A:Cov2)(h:V→ℝ)(z:V)(hd:DifferentiableAt ℝ h z):
    let j:=actualStationaryGraphWrittenInclusion h
    let N:=stationaryGraphNormalCoord A (actualGraphVerticalPhysicalSlope h) (j z)
    (A (j z)).transpose=A (j z) → IsUnit (A (j z)).det →
    0<actualGraphNativeFullJetPressure A (actualGraphFullJetDisplay h z) →
    chartB A (j z) N N= -1 ∧ ∀v,chartB A (j z) N (fderiv ℝ j z v)=0 :=by
  intro j N sym det pos
  have inv:((A (j z))⁻¹).transpose=(A (j z))⁻¹:=by rw [Matrix.transpose_nonsing_inv,sym]
  have slope:actualGraphVerticalPhysicalSlope h (j z)=fun k=>(actualGraphFullJetDisplay h z).2.2 k:=by
    unfold j actualGraphVerticalPhysicalSlope actualStationaryGraphWrittenInclusion actualGraphFullJetDisplay
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have seen:actualGraphNativeFullJetPressure A (actualGraphFullJetDisplay h z)=
      stationaryGraphPressure A (actualGraphVerticalPhysicalSlope h) (j z):=by
    unfold actualGraphNativeFullJetPressure
    change stationaryGraphPressure A (fun _ k=>(actualGraphFullJetDisplay h z).2.2 k) (j z)=_
    simp only [stationaryGraphPressure,slope]
  exact actualGraph_same_tilted_vertical_pressure_pays_the_unit_normal_and_orthogonality_of_the_true_height
    A h z hd sym det inv (seen ▸ pos)

end
end EMClassification.Tod3.C30RSeatFlux

#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_genuine_closed_finite_shape_already_pays_both_signed_gauss_tensors_and_their_exact_original_positive_spacetime_readings
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_actual_positive_pressure_of_the_same_signed_roof_pays_its_true_unit_sharp_normal_and_three_tangent_orthogonalities
