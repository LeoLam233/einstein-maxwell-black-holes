import _native_ldh_flux_15.C30RSeatFluxCompatCornerPlane
import _native_ldh_flux_15.C30RSeatFluxCompatFaceRaise

/-! The original one-side bifurcation room is paired with the
actual horizontal section at the same event. Once their two
screen images agree, the original four mixed zeros give the
zero of ds(Z). Neither T's tangency in the horizontal chart
nor a candidate normal vector is supplied as an extra datum. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4 SpinClifford
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11500000

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

theorem actual_spin_the_same_original_selected_compact_face_mixed_slots_give_the_real_horizontal_zero_normal_curvature_current
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (D : H.OriginalOneSideCornerJetBox p)
    (J : SpaceModel→L[ℝ]SpaceTimeModel) (ℓ : SpaceModel→L[ℝ]ℝ)
    (X Z : SpaceModel) (α δ lam κ : ℝ) (δ₀ : 0<δ)
    (F : Ix4→Cov2) (c : Ix4→ℝ) :
    let Y := OriginalCornerTransversePlane D.axis
    let z := extChartAt STModel p p
    let Jlip := fun y : Y=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    let S₀ := (fderiv ℝ Jlip 0).range
    let B := chartB (coordTensor H.g p) z
    let T := α • writtenGenerator H.flow p z
    let R := actualNativeFiniteFaceRankMetric B T δ lam
    let U := actualNativeFiniteFaceTangentialRank B T lam
    let l := D.nativeCornerSheetNullAxis D.lowerSpatialContinuation 0
    let k := D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0
    let C := fun i=>chartB (F i) z
    writtenGenerator H.flow p z∈S₀ →
    ℓ.ker.map J.toLinearMap=S₀ →
    (∀ (i : Ix4) (a : Y),C i l (fderiv ℝ Jlip 0 a)=0 ∧ C i k (fderiv ℝ Jlip 0 a)=0) →
    1+lam*B T T≠0 →
    (∀ u v,B u v=B v u) →
    (∀ w : SpaceModel,w≠0→0<R (J w) (J w)) →
    (∀ w : SpaceModel,R (J X) (J w)=κ*R T (J w)) →
    (∀ w : SpaceModel,R (J Z) (J w)=∑ i : Ix4,c i*C i (U (J w)) (U (J X))) →
    ℓ Z=0 := by
  intro Y z Jlip S₀ B T R U l k C tg same mixed q sym positive shift form
  have T₀ : T∈ℓ.ker.map J.toLinearMap := by
    rw [same]
    exact S₀.smul_mem α tg
  obtain ⟨v,hv,hT⟩ := T₀
  have zero : ℓ v=0 := hv
  have old := (actual_spin_the_identical_original_selected_corner_has_its_genuine_old_spacetime_normal_plane_paid_by_the_two_physical_null_columns_for_all_original_two_forms
    H p D C mixed).2
  have Z0 (i : Ix4) (n w : SpaceTimeModel) :
      (∀ a∈ℓ.ker.map J.toLinearMap,B n a=0)→w∈ℓ.ker.map J.toLinearMap→C i n w=0 := by
    rw [same]
    exact old i n w
  exact actual_native_the_real_fixed_original_face_height_pays_its_zero_Z_normal_flux_using_the_same_raised_Gram_covector_and_no_extra_gradient_data
    B T δ lam κ δ₀ q sym J ℓ v X Z hT.symm zero C c positive shift form Z0

#print axioms actual_spin_the_same_original_selected_compact_face_mixed_slots_give_the_real_horizontal_zero_normal_curvature_current
end
end EMClassification.Tod3.SpinEnd
