import TOD6_OTHER_END_ACTUAL_SAME_LIP_EXACT_DIFFERENTIAL_KERNEL
import TOD6_OTHER_END_ACTUAL_AT_THE_SHARED_REAL_CORNER_ITSELF_BOTH_ORIGINAL_SHEET_PARAMETRIZATIONS_READ_THE_TRUE_NULL_VELOCITY_OF_THEIR_SPATIAL_AXES_IN_THE_SAME_AMBIENT_SPACETIME_CHART
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_SPACELIKE_R5
import NULL_AREA_GRADIENT_READ
import _native_ldh_flux_15.C30RSeatFluxCompatCornerAxes

/-! The actual one-side C30R corner room gives the exact old normal
plane needed by the regular horizontal metric. Both primitive axes
are the duals of precisely the conormals whose common kernel is the
actual embedded lip. There is no free null framing or duplicate
old Maxwell box in transporting a mixed zero. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

theorem actual_spin_the_identical_original_selected_corner_has_its_genuine_old_spacetime_normal_plane_paid_by_the_two_physical_null_columns_for_all_original_two_forms
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (D : H.OriginalOneSideCornerJetBox p)
    {I : Type*} (F : I→ChartBilinear) :
    let Y := OriginalCornerTransversePlane D.axis
    let e := extChartAt STModel p
    let z := e p
    let J := fun y : Y=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    let A := (fderiv ℝ J 0).range
    let B := chartB (coordTensor H.g p) z
    let l := D.nativeCornerSheetNullAxis D.lowerSpatialContinuation 0
    let k := D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0
    (∀ (i : I) (u : Y),F i l (fderiv ℝ J 0 u)=0 ∧ F i k (fderiv ℝ J 0 u)=0) →
    (∀ v,v∈A↔B l v=0 ∧ B k v=0) ∧
    (∀ i n v,(∀ w∈A,B n w=0)→v∈A→F i n v=0) := by
  intro Y e z J A B l k rows
  let G := coordTensor H.g p
  let N := originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
  let P := originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
  have src := mem_extChartAt_source (I:=STModel) p
  have tar : z∈e.target := e.map_source src
  have unit : IsUnit (G z).det :=
    isUnit_iff_ne_zero.mpr (actualWritten_lorentz_det_negative H.g H.lorentz p tar).ne
  have sym (v w : SpaceTimeModel) : B v w=B w v := by
    change chartB G z v w=chartB G z w v
    simp only [G,z,e,chartB_read_at_source H.g p p src]
    obtain ⟨L,hL⟩ := H.lorentz p
    rw [hL,hL,mul_comm (L (chartBackward p p v) 0)]
    congr 1
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  obtain ⟨_,lr,ln,ll,_⟩ := D.both_original_sheet_events_at_the_common_lip_have_the_same_center_and_their_spatial_generator_derivatives_are_the_actual_nonzero_physical_null_axis_columns_there
    D.lowerSpatialContinuation (by simp)
  obtain ⟨_,kr,_,kk,_⟩ := D.both_original_sheet_events_at_the_common_lip_have_the_same_center_and_their_spatial_generator_derivatives_are_the_actual_nonzero_physical_null_axis_columns_there
    D.upperSpatialContinuation (by simp)
  have nPair (v : SpaceTimeModel) : B l v= -N v := by
    rw [sym l v]
    change chartB G z v l=_
    change l= -chartGradient G N z at lr
    rw [lr,map_neg,chartGradient_pair _ _ _ _ unit,N.hasFDerivAt.fderiv]
  have pPair (v : SpaceTimeModel) : B k v= -P v := by
    rw [sym k v]
    change chartB G z v k=_
    change k= -chartGradient G P z at kr
    rw [kr,map_neg,chartGradient_pair _ _ _ _ unit,P.hasFDerivAt.fderiv]
  have d := D.other_end_actual_same_lip_differential_exact_two_conormal_kernel
  have screen (v : SpaceTimeModel) : v∈A↔B l v=0 ∧ B k v=0 := by
    simp only [nPair,pPair,neg_eq_zero]
    exact d.2 v
  have pos (v : SpaceTimeModel) (vA : v∈A) (vn : v≠0) : 0<B v v := by
    rcases vA with ⟨u,rfl⟩
    apply D.same_box_actual_lip_center_is_spacelike u
    intro h
    apply vn
    rw [h,map_zero]
  have lk := actual_spin_the_original_nonzero_null_axis_and_its_positive_common_screen_force_the_true_cross_pairing_nonzero
    B A l k sym ln ll screen pos
  refine ⟨screen,fun i=>?_⟩
  exact actual_spin_the_genuine_maxwell_or_corrected_Komar_mixed_zero_on_both_true_null_axes_pays_every_normal_of_that_exact_screen
    B A l k sym ll kk lk screen pos (F i)
    (fun _ w=>by rcases w with ⟨u,rfl⟩;exact (rows i u).1)
    (fun _ w=>by rcases w with ⟨u,rfl⟩;exact (rows i u).2)

#print axioms actual_spin_the_identical_original_selected_corner_has_its_genuine_old_spacetime_normal_plane_paid_by_the_two_physical_null_columns_for_all_original_two_forms
end
end EMClassification.Tod3.SpinEnd
