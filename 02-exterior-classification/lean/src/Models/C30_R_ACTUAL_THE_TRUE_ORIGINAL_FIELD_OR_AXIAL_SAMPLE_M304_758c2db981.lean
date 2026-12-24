import TOD2_FORWARD_KN_ACTUAL_AN_ACTUAL_NORMALIZED_STATIONARY_SECTION_AND_ITS_ORIGINAL_CHARTS_OWN_THE_FULL_RANK_FOR_THE_KOMAR_HODGE_SIGN_AND_EVERY_SP_H45A007F96F_M106
import TOD2_C30R_ACTUAL_THE_ORIGINAL_SIGNED_MAGNETIC_ERNST_HEIGHT_IS_READ_ON_THE_ENTIRE_DEVELOPED_EXTERIOR_IN_EITHER_HANDEDNESS_WITH_THE_PHYSICAL_DETERMINANT_AND_NO_POLAR_EXCEPTIONS_M275
/-! The same time generator is kept as the first column. At a given event the two true section maps have one transition J and the ambient spacetime orientation therefore reads its *signed* determinant, including if the developing chart was initially unmarked. Local constancy of the physical orientation then selects its one global sign on the genuine exterior, without needing to sample a nonzero angular or electromagnetic field. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4 SpinClifford SpinEnd RestHarmonic ChartCovariance SpatialChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9600000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_one_original_stationary_column_and_the_three_physical_section_columns_transform_the_true_induced_Hodge_sign_by_the_actual_signed_determinant_of_any_smooth_spatial_rechart_at_that_event
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside)
    (s t:SpaceModel→M) (f:SpaceModel→SpaceModel) (y:SpaceModel)
    (native:ContMDiffAt NativeSpaceModel STModel ∞ t (f y)) (fd:DifferentiableAt ℝ f y)
    (germ:s=ᶠ[𝓝 y](t∘f)):
    restMassActualNativeSectionPointSign H o s y=
      restMassActualNativeSectionPointSign H o t (f y)*restMassActualDetOrientation (SpatialChartCovariance.actualChartJacobian f y).det:=by
  let p:=t (f y)
  let χ:=extChartAt STModel p
  let b:=χ∘t
  let a:=χ∘s
  let J:=SpatialChartCovariance.actualChartJacobian f y
  let w:=writtenGenerator H.flow p (χ p)
  have sy:s y=p:=germ.self_of_nhds
  have ambient:ContMDiffOn STModel NativeSpaceTimeModel ∞ χ χ.source:=by
    simpa only [χ,extChartAt_source] using (contMDiffOn_extChartAt:ContMDiffOn STModel NativeSpaceTimeModel ∞
      (extChartAt STModel p) (chartAt E p).source)
  have bd:DifferentiableAt ℝ b (f y):=(contMDiffAt_iff_contDiffAt.mp
    ((ambient.contMDiffAt ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))).comp (f y) native)).differentiableAt (by simp)
  have ab:a=ᶠ[𝓝 y](b∘f):=germ.mono (fun _ h=>congrArg χ h)
  have df:fderiv ℝ a y=(fderiv ℝ b (f y)).comp (fderiv ℝ f y):=ab.fderiv_eq.trans (fderiv_comp y bd fd)
  have col(i:Ix3):fderiv ℝ f y (endUnitAxis i)=∑j:Ix3,J j i • endUnitAxis j:=by
    calc
      _=∑j:Ix3,(fderiv ℝ f y (endUnitAxis i)) j • endUnitAxis j:=(sum_smul_endUnitAxis _).symm
      _=_:=Finset.sum_congr rfl (fun j _=>congrArg (fun z:ℝ=>z • endUnitAxis j) (SpatialChartCovariance.actual_axis_jacobian f y fd j i).symm)
  have im(v:E)(i:Ix4):(∑j:Ix4,(1:Matrix Ix4 Ix4 ℝ) i j*v j)=v i:=congrFun (Matrix.one_mulVec (fun j:Ix4=>v j)) i
  have frame:=rest_mass_actual_section_frame_transition 1 J w w (fderiv ℝ a y) (fderiv ℝ b (f y)) (fun i=>im w i)
    (fun i k=>by
      rw [im,df,ContinuousLinearMap.comp_apply,col]
      let A:SpaceModel→L[ℝ]ℝ:=(axisRead i).comp (fderiv ℝ b (f y))
      change A (∑j:Ix3,J j k • endUnitAxis j)=∑j:Ix3,A (endUnitAxis j)*J j k
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _=>by rw [map_smul,smul_eq_mul,mul_comm])
  rw [Matrix.one_mul] at frame
  have eq:restMassActualNativeSectionAmbientFrame H s p y=
      restMassActualNativeSectionAmbientFrame H t p (f y)*restMassActualSpatialBlockExtended J:=by
    unfold restMassActualNativeSectionAmbientFrame
    rw [sy]
    exact frame
  have dd:=congrArg Matrix.det eq
  rw [Matrix.det_mul,rest_mass_actual_spatial_block_extended_det] at dd
  change o.sign (s y) (extChartAt STModel (s y) (s y))*restMassActualDetOrientation (restMassActualNativeSectionAmbientFrame H s (s y) y).det=
    o.sign p (χ p)*restMassActualDetOrientation (restMassActualNativeSectionAmbientFrame H t p (f y)).det*restMassActualDetOrientation J.det
  rw [sy,dd,rest_mass_actual_det_orientation_product,mul_assoc]

theorem kn_actual_a_single_global_developed_orbit_chart_has_exactly_one_true_spacetime_Hodge_handedness_on_its_whole_connected_cartesian_target_as_read_against_the_actual_stationary_field_and_the_marked_spacelike_section
    {B:Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside)
    (κ:B→M) (s:ContMDiff CutModel STModel ∞ κ) (go:∀q,κ q∈H.outside)
    (C:ActualSpatialMetricAtlas B) (e:OpenPartialHomeomorph B SpaceModel) (base:B) (all:e.source=univ)
    (connected:IsPreconnected e.target) (ei:ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (ec:∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q)
    (ci:∀q,ContMDiffAt NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q q))
    (marked:∀q,restMassActualNativeSectionPointSign H o (κ∘(C.chart q).symm) (C.chart q q)=1)
    (regular:∀y∈e.target,(SpatialChartCovariance.actualChartJacobian (C.chart (e.symm y)∘e.symm) y).det≠0):
    ∃η:ℝ,(η=1 ∨ η= -1) ∧ ∀y∈e.target,
      restMassActualNativeSectionPointSign H o (κ∘e.symm) y=η ∧
      (if 0<(SpatialChartCovariance.actualChartJacobian (C.chart (e.symm y)∘e.symm) y).det then (1:ℝ) else -1)=η:=by
  let S₀:=restMassActualNativeSectionPointSign H o (κ∘e.symm)
  let s₀:=κ∘e.symm
  have sx:ContMDiffOn NativeSpaceModel STModel ∞ s₀ e.target:=s.comp_contMDiffOn ei
  have form(y:SpaceModel)(hy:y∈e.target):
      S₀ y=(if 0<(SpatialChartCovariance.actualChartJacobian (C.chart (e.symm y)∘e.symm) y).det then (1:ℝ) else -1):=by
    let q:=e.symm y
    let a:=C.chart q
    let f:=a∘e.symm
    let j:=(SpatialChartCovariance.actualChartJacobian f y).det
    have near:s₀=ᶠ[𝓝 y]((κ∘a.symm)∘f):=by
      apply ((e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hy)).tendsto.eventually (a.open_source.mem_nhds (C.memSource q))).mono
      intro z hz
      change κ (e.symm z)=κ (a.symm (a (e.symm z)))
      rw [a.left_inv hz]
    have ds:DifferentiableAt ℝ f y:=(contMDiffAt_iff_contDiffAt.mp
      ((ec q).comp y (ei.contMDiffAt (e.open_target.mem_nhds hy)))).differentiableAt (by simp)
    have read:=kn_actual_one_original_stationary_column_and_the_three_physical_section_columns_transform_the_true_induced_Hodge_sign_by_the_actual_signed_determinant_of_any_smooth_spatial_rechart_at_that_event
      H o s₀ (κ∘a.symm) f y (s.contMDiffAt.comp (f y) (ci q)) ds near
    change S₀ y=restMassActualNativeSectionPointSign H o (κ∘(C.chart q).symm) (C.chart q q)*restMassActualDetOrientation j at read
    rw [marked,one_mul] at read
    change S₀ y=(if 0<j then (1:ℝ) else -1)
    rw [read,restMassActualDetOrientation]
    have nz:j≠0:=regular y hy
    split_ifs with pos
    · rw [abs_of_pos pos,div_self nz]
    · rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt pos) nz),div_neg,div_self nz]
  have sign(y:SpaceModel)(hy:y∈e.target):S₀ y=1 ∨ S₀ y= -1:=by rw [form y hy];split_ifs <;> simp
  have continuous:ContinuousOn S₀ e.target:=by
    intro y hy
    have nz:(restMassActualNativeSectionAmbientFrame H s₀ (s₀ y) y).det≠0:=by
      intro bad
      have zy:S₀ y=0:=by
        change o.sign (s₀ y) (extChartAt STModel (s₀ y) (s₀ y))*restMassActualDetOrientation (restMassActualNativeSectionAmbientFrame H s₀ (s₀ y) y).det=0
        rw [bad];simp [restMassActualDetOrientation]
      rcases sign y hy with p|p <;> linarith only [p,zy]
    have constancy:=rest_mass_actual_native_section_point_sign_local H o s₀ e.target e.open_target sx (fun z _=>go (e.symm z)) y hy nz
    exact ((continuousAt_const:ContinuousAt (fun _y:SpaceModel=>S₀ y) y).congr constancy.symm).continuousWithinAt
  have anchor:e base∈e.target:=e.map_source (all.symm ▸ mem_univ base)
  refine ⟨S₀ (e base),sign _ anchor,?_⟩
  intro y hy
  have same:S₀ y=S₀ (e base):=by
    by_contra no
    have mp(a b:SpaceModel)(ha:a∈e.target)(hb:b∈e.target)(A:S₀ a= -1)(B:S₀ b=1):False:=by
      obtain ⟨z,hz,mid⟩:=connected.intermediate_value₂ ha hb continuous (continuousOn_const:(ContinuousOn (fun _:SpaceModel=>(0:ℝ)) e.target))
        (by linarith only [A]) (by linarith only [B])
      change S₀ z=0 at mid
      rcases sign z hz with t|t <;> linarith only [t,mid]
    rcases sign y hy with a|a <;> rcases sign _ anchor with b|b
    · exact no (a.trans b.symm)
    · exact mp _ _ anchor hy b a
    · exact mp _ _ hy anchor a b
    · exact no (a.trans b.symm)
  exact ⟨same,(form y hy).symm.trans same⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_original_stationary_column_and_the_three_physical_section_columns_transform_the_true_induced_Hodge_sign_by_the_actual_signed_determinant_of_any_smooth_spatial_rechart_at_that_event
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_global_developed_orbit_chart_has_exactly_one_true_spacetime_Hodge_handedness_on_its_whole_connected_cartesian_target_as_read_against_the_actual_stationary_field_and_the_marked_spacelike_section
