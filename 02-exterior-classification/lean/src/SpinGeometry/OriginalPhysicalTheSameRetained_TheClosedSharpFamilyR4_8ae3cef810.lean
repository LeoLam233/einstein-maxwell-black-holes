import C30RTod5TheActualOriginalStationaryRoomSuppliesItsOwnInverseFourColumnR6
import C30RSeatHorizontalFuturePaths

/-! In a retained, unmodified DOC room the original physical time
orientation itself supplies the parameter-independent future affine
column needed in the comparison argument.  The stationary generator
need not be timelike.  No auxiliary future vector is prescribed. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic
  Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- The original timelike direction is transferred through the exact
stationary source inverse and normalized to affine time one. Its true
spacetime event and direction do not depend on the sharp parameter. -/
theorem c30rTod2_each_retained_original_stationary_room_has_its_true_future_affine_column_from_the_matched_clock_for_the_entire_closed_sharp_family
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (t : M→ℝ) (tS : ContMDiffOn STModel RModel ∞ t H.outside)
    (tR : ∀ a q,t (D.product (a,q)).val=a)
    (tP : ∀ (q:H.actualOutsideOpen) v,FutureCausal H.g H.timeDirection q.val v→
      0<(show ℝ from mfderiv STModel RModel t q.val v))
    (p : C30RBase H) (z : SpaceTimeModel) (hz:c30rInsideSource H p z)
    (low : c30rOriginalF H (c30rSourceRoom D p z)<1) :
    ∃ v:SpaceModel,∃ a:ℝ,0<a ∧
      let f := c30rSourceRoom D p
      let X := actualAxisRepack.symm ((1:ℝ),v)
      mfderiv STModel STModel f z X=a • H.timeDirection (f z) ∧
      ∀ s∈Icc (0:ℝ) 1,chartB (c30rGSharpFromOriginal D Q p s) z X X<0 := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  let f := c30rSourceRoom D p
  let q : H.actualOutsideOpen :=
    D.product ((actualAxisRepack z).1,(extChartAt CutModel p).symm (actualAxisRepack z).2)
  have inside : f z∈H.outside := q.property
  obtain ⟨J,Jr⟩ := c30rTod5_actual_untouched_stationary_room_pays_its_own_all_four_tangent_columns_without_any_graph
    D p z hz
  have clock : t∘f=(axisRead 0:SpaceTimeModel→ℝ) := by
    funext y
    change t (D.product ((actualAxisRepack y).1,(extChartAt CutModel p).symm (actualAxisRepack y).2)).val=(axisRead 0) y
    rw [tR]
    rfl
  have tD := ((tS.contMDiffAt (H.actualOutside_isOpen.mem_nhds inside)).mdifferentiableAt (by simp))
  have dt (u:SpaceTimeModel) : mfderiv STModel RModel t (f z) (J u)=u 0 := by
    have e := mfderiv_comp_apply (I:=STModel) (I':=STModel) (I'':=RModel) z tD
      ((c30rSourceRoomSmooth D p z hz).mdifferentiableAt (by simp)) u
    rw [clock,(axisRead 0).hasFDerivAt.hasMFDerivAt.mfderiv,←Jr] at e
    exact e.symm
  let w := J.symm (H.timeDirection (f z))
  have wJ : J w=H.timeDirection (f z) := J.apply_symm_apply _
  have temporal : 0<(show ℝ from mfderiv STModel RModel t (f z) (J w)) := by
    rw [wJ]
    exact tP q (H.timeDirection q.val) ⟨(H.timelike_direction _).le,H.timelike_direction _⟩
  have wp : 0<w 0 := by
    rw [dt w] at temporal
    exact temporal
  let a := (w 0)⁻¹
  let v := (actualAxisRepack (a • w)).2
  have split : actualAxisRepack (a • w)=((1:ℝ),v) := by
    apply Prod.ext
    · change a*w 0=1
      exact inv_mul_cancel₀ wp.ne'
    · rfl
  have e : actualAxisRepack.symm ((1:ℝ),v)=a • w := by
    rw [←split,ContinuousLinearEquiv.symm_apply_apply]
  have physical : mfderiv STModel STModel f z (actualAxisRepack.symm ((1:ℝ),v))=
      a • H.timeDirection (f z) := by
    let X := actualAxisRepack.symm ((1:ℝ),v)
    have col : mfderiv STModel STModel f z X=J X :=
      congrArg (fun F:SpaceTimeModel→L[ℝ]TVec (c30rSourceRoom D p z)=>F X) Jr.symm
    calc
      _=J X:=col
      _=J (a • w):=congrArg J e
      _=a • H.timeDirection (f z):=by rw [map_smul,wJ]
  have ap : 0<a := inv_pos.mpr wp
  refine ⟨v,a,ap,physical,?_⟩
  intro s hs
  rw [c30rTrueSharpChartAllTangentRead D Q p s z hz,physical]
  apply c30rGlobalSharpPreservesOriginalTimelike Q s hs _ low
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  exact mul_neg_of_pos_of_neg ap (mul_neg_of_pos_of_neg ap (H.timelike_direction _))

#print axioms c30rTod2_each_retained_original_stationary_room_has_its_true_future_affine_column_from_the_matched_clock_for_the_entire_closed_sharp_family
end
end EMClassification.Tod4
