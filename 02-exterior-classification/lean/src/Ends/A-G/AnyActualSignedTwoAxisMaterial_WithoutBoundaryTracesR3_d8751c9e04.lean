import C30RSeatEndsTheThreeSignedErnstCovectorsOfOneGenuineOrVirtuallyCompletedEndHaveTheirFullSmoothValuesAndTheLiteralPhysicalPrimitiveDifferentialsOnEveryActualPositivePoint
import C30RSeatEndsAnyConnectedTruePositiveRegionOfAVirtualOrSignedMaterialEndWriterInheritsOneAndTheSameOriginalOrientationSignWithoutGivingAnEventToItsMissingCornerR2
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_TRUE_MAXWELL_POTENTIALS_AND_THE_CORRECTED_ORIGINAL_GRAVITATIONAL_TWIST_EXTEND_FROM_THE_SAME_ORIENTED_FINITE_HORIZON_CHAMBER_WITHOUT_THREE_ASSUMED_BOUNDARY_TRACES_M100
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod3.Recovery Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The value of X at the origin does not occur in any assumption; only its
open positive quadrant is physical.  The orientation sign, the raw Hodge
and Komar rows, the three primitive traces, and their constants are all
produced, not supplied, and all three restrictions use the same X and D. -/
theorem the_original_ernst_potentials_on_the_whole_actual_positive_quadrant_extend_across_its_true_material_origin_even_if_that_origin_is_not_a_spacetime_event
    (H:ClassificationInput (M:=M) (S:=S)){t₀:ℝ}(D:RestActualOriginalPhysicalEndReceipt H t₀)
    (X:E→M)(O:Set E)(oo:IsOpen O)(p:E)(po:p∈O)(za:p 0=0)(zb:p 1=0)
    (G F:Cov2)(T:E→E)(gs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G z i j) O)
    (fs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>F z i j) O)(ts:ContDiffOn ℝ ∞ T O)(det:∀z∈O,(G z).det<0)
    (read:∀x∈O,0<x 0→0<x 1→ContMDiffAt STModel STModel ∞ X x ∧ X x∈H.outside ∧
      G x=restMassActualNativeSpacetimeTensorPull X H.g x ∧ F x=restMassActualNativeSpacetimeTensorPull X H.F x ∧
      mfderiv STModel STModel X x (T x)=H.T (X x)):
    ∃W:Set E,∃A B Ψ:E→ℝ,IsOpen W ∧ p∈W ∧ W⊆O ∧ ContDiffOn ℝ ∞ A W ∧ ContDiffOn ℝ ∞ B W ∧
      ContDiffOn ℝ ∞ Ψ W ∧ ∀x∈W,0<x 0→0<x 1→A x=D.electric (X x) ∧ B x=D.magnetic (X x) ∧ Ψ x=D.twist (X x):=by
  obtain ⟨r,rp,sub⟩:=Metric.isOpen_iff.mp oo p po
  let V:=Metric.ball p r
  have pv:p∈V:=Metric.mem_ball_self rp
  let a:Fin 2→E→ℝ:=fun i=>if i=0 then axisRead 0 else axisRead 1
  let U:Set E:={x|x∈V ∧ ∀i,0<a i x}
  let Q:Set E:={x|0<x 0} ∩ {x|0<x 1}
  have qu:U=V∩Q:=by
    ext x
    change (x∈V ∧ ∀i,0<a i x) ↔ x∈V ∧ 0<x 0 ∧ 0<x 1
    constructor
    · rintro ⟨h,k⟩
      exact ⟨h,by simpa [a,axisRead] using k 0,by simpa [a,axisRead] using k 1⟩
    · rintro ⟨h,k,l⟩
      refine ⟨h,fun i=>?_⟩
      by_cases z:i=0
      · simpa [a,z,axisRead] using k
      · simpa [a,z,axisRead] using l
  have uc:IsPreconnected U:=by
    rw [qu];exact ((convex_ball p r).inter ((convex_halfSpace_gt (axisRead 0).toLinearMap.isLinear (0:ℝ)).inter
      (convex_halfSpace_gt (axisRead 1).toLinearMap.isLinear (0:ℝ)))).isPreconnected
  have reg(i:Fin 2):ContDiffOn ℝ ∞ (a i) V:=by by_cases z:i=0 <;> simp only [a,z,ite_true,ite_false] <;> exact ContinuousLinearMap.contDiff _ |>.contDiffOn
  have zero(i:Fin 2):a i p=0:=by by_cases z:i=0 <;> simp [a,z,axisRead,za,zb]
  let v:E:=eAxis 0+eAxis 1
  have inward(i:Fin 2):0<fderiv ℝ (a i) p v:=by
    by_cases z:i=0
    · simp only [a,if_pos z,ContinuousLinearMap.fderiv];simp [v,eAxis,axisRead]
    · simp only [a,if_neg z,ContinuousLinearMap.fderiv];simp [v,eAxis,axisRead]
  obtain ⟨uo,V₁,w,_,pw,good,_⟩:=
    kn_actual_finitely_many_true_smooth_defining_heights_with_one_strictly_inward_direction_produce_an_open_neighborhood_of_their_common_event_and_a_single_fixed_inward_translation_for_all_points_of_the_same_chamber
      V Metric.isOpen_ball p v pv a reg zero inward
  have cost(x:E)(hx:x∈U):=read x (sub hx.1) ((qu ▸ hx).2.1) ((qu ▸ hx).2.2)
  have live:MapsTo X U H.outside:=fun x hx=>(cost x hx).2.1
  have smooth:ContMDiffOn STModel STModel ∞ X U:=fun x hx=>(cost x hx).1.contMDiffWithinAt
  obtain ⟨σ,unit,orient⟩:=every_true_connected_positive_spacetime_material_writer_has_a_single_original_Hodge_orientation_without_postulating_a_virtual_spacetime_corner
    D.orientation H.g X U uo uc (p+w) (good p pw) live smooth (fun x hx=>by rw [←(cost x hx).2.2.1];exact (det x (sub hx.1)).ne)
  have sign(x:E)(hx:x∈U):0<σ*D.orientation.sign (X x) ((extChartAt STModel (X x)) (X x))*
      (actualChartJacobian ((extChartAt STModel (X x))∘X) x).det:=by
    rw [the_actual_material_frame_matrix_is_the_jacobian_of_the_same_old_receiving_chart X _ x (cost x hx).1 (mem_extChartAt_source _)]
    exact orient x hx _ (mem_extChartAt_source _)
  obtain ⟨es,bs,ws,der⟩:=the_same_signed_stationary_metric_and_two_form_pay_all_three_true_Ernst_differentials_on_the_positive_material_region_even_if_the_corner_is_not_in_spacetime
    H D X V U Metric.isOpen_ball uo (fun x hx=>hx.1) smooth live G F T (fun i j=>(gs i j).mono sub) (fun i j=>(fs i j).mono sub)
    (ts.mono sub) (fun x hx=>det x (sub hx)) (fun x hx=>(cost x hx).2.2.1) (fun x hx=>(cost x hx).2.2.2.1)
    (fun x hx=>(cost x hx).2.2.2.2) σ unit sign
  obtain ⟨W,A,B,Ψ,wo,wp,wsub,as_,bs_,ps_,er,br,pr,_⟩:=
    kn_actual_the_original_electric_magnetic_and_corrected_twist_potentials_have_simultaneous_smooth_one_sided_representatives_in_one_true_open_collar_of_the_marked_finite_face_without_prescribing_any_of_their_values_on_the_boundary
      V Metric.isOpen_ball p v pv a reg zero inward _ _ _ es bs ws (D.electric∘X) (D.magnetic∘X) (D.twist∘X)
        (fun x hx=>(der x hx).1) (fun x hx=>(der x hx).2.1) (fun x hx=>(der x hx).2.2)
  refine ⟨W,A,B,Ψ,wo,wp,wsub.trans sub,as_,bs_,ps_,?_⟩
  intro x hx a₁ b₁
  have pos:x∈U:=qu.symm ▸ (show x∈V∩Q from ⟨wsub hx,a₁,b₁⟩)
  exact ⟨er ⟨hx,pos⟩,br ⟨hx,pos⟩,pr ⟨hx,pos⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_ernst_potentials_on_the_whole_actual_positive_quadrant_extend_across_its_true_material_origin_even_if_that_origin_is_not_a_spacetime_event
