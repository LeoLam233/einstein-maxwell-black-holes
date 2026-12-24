import C30RTod5TheSameReciprocalFermiCenterHasTheTrueCompletedScreenAndItsOriginalPhysicalPositiveInverse
import C30RSeatEndsTheActualPositiveStationaryReturnOfAnyChosenFinalFermiOrMaterialWriterPaysAllSharpNondegenerateOrdersOfTheTwoOriginalFieldsOnItsTrueAngularFootR2
import C30RSeatEndsTheSameActualPhysicalMetricKeepsItsNondegenerateDiagonalMeanCurvatureBoundInTheTrueQuadrantAndEveryStationaryTranslateOfThatRoomR4
open Set Filter Function Metric TopologicalSpace
open scoped ContDiff Topology Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => ℝ×ℝ
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold 𝓘(ℝ,Y) ∞ C]


/-- This is a patch of the actual marked end on the exterior side.
The signed tensors live on the coordinate room, not on an enlarged
spacetime. Its one inverse labels precisely the given angular points. -/
def OriginalCountedRindlerRoom {B:Type*}
 (H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×B→M)
 (X:E→M)(L:Y→B)(κ:ℝ)(x:E):Prop:=
 ∃O:Opens E,∃g f:Cov2,x∈O ∧
 (∀a b,ContDiffOn ℝ ∞ (fun z=>g z a b) O ∧ ContDiffOn ℝ ∞ (fun z=>f z a b) O) ∧
 (∀z∈O,(g z).det<0) ∧
 (∀z∈O,0<z 0→0<z 1→PhysicalRegularAt X z ∧ X z∈H.outside ∧ X z=G ((z 0,z 1),L (z 2,z 3)) ∧
    g z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ f z=restMassActualNativeSpacetimeTensorPull X H.F z) ∧
 (∀u v:E,chartB g x u v=(u 0*v 1+u 1*v 0)/2+
     chartB g x (c30rTod5LiftArmScreen (u 2,u 3)) (c30rTod5LiftArmScreen (v 2,v 3))) ∧
 (∀v:Y,v≠0→0<chartB g x (c30rTod5LiftArmScreen v) (c30rTod5LiftArmScreen v)) ∧
 (∀K:Set E,IsCompact K→K⊆O→(∀z∈K,z 0=0∧z 1=0)→
   ∃w>0,(∀y∈K,∀r∈Icc (0:ℝ) w,y+r • (eAxis 0+eAxis 1)∈O) ∧
   originalChargedAllOrderDiagonalPrices κ g K w ∧ originalChargedAllOrderDiagonalPrices κ f K w) ∧
 ∃c>0,∀z∈O,0<z 0→0<z 1→∀s:ℝ,let B:=restMassActualNativeSpacetimeTensorPull ((H.flow.eval s)∘X) H.g
    originalDiagonalInverseSquare B z<0 ∧ |originalDiagonalMeanCurvature B z|<c

theorem the_literal_one_sided_event_reading_and_true_return_of_the_original_counted_chart_give_its_two_field_rindler_model_and_all_time_level_curvatures
 {B:Type*}(H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×B→M)(X:E→M)(L:Y→B)
 (T a κ d:ℝ)(ag:1<a)(dp:0<d)(x:E)(z0:x 0=0)(z1:x 1=0)
 (ret:∀p∈truePositiveNormalSquare d,(a*p.1,p.2/a)∈truePositiveNormalSquare d→∀y,
   H.flow.eval T (G (p,y))=G ((a*p.1,p.2/a),y))
 (same:∀ᶠ z:E in 𝓝 x,0<z 0→0<z 1→X z=G ((z 0,z 1),L (z 2,z 3)))
 (U:Opens E)(ux:x∈U)(g f:Cov2)
 (smooth:∀u v,ContDiffOn ℝ ∞ (fun z=>g z u v) U ∧ ContDiffOn ℝ ∞ (fun z=>f z u v) U)
 (neg:∀z∈U,(g z).det<0)
 (physical:∀z∈U,0<z 0→0<z 1→PhysicalRegularAt X z ∧ X z∈H.outside ∧
     g z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ f z=restMassActualNativeSpacetimeTensorPull X H.F z)
 (norms:∀u v:E,chartB g x u v=(u 0*v 1+u 1*v 0)/2+
     chartB g x (c30rTod5LiftArmScreen (u 2,u 3)) (c30rTod5LiftArmScreen (v 2,v 3)))
 (screen:∀v:Y,v≠0→0<chartB g x (c30rTod5LiftArmScreen v) (c30rTod5LiftArmScreen v))
 (tim:originalDiagonalInverseSquare g x<0):
 OriginalCountedRindlerRoom H G X L κ x:=by
 classical
 obtain ⟨V,vo,vx,vu,c,cp,cur⟩:=one_actual_smooth_two_axis_extension_with_timelike_diagonal_at_its_corner_pays_the_true_mean_curvature_bound_for_the_physical_tubes_at_every_stationary_translate
    H X g U U.isOpen x ux (fun a b=>(smooth a b).1) (fun z h=>(neg z h).ne) (fun z h a b=>(physical z h a b).2.2.1) tim
 obtain ⟨N,ne,no,nx⟩:=_root_.mem_nhds_iff.mp same
 let O:Opens E:=⟨(V∩N)∩{z:E|z 0<d ∧ z 1<d},(vo.inter no).inter ((isOpen_lt (axisRead 0).continuous continuous_const).inter (isOpen_lt (axisRead 1).continuous continuous_const))⟩
 have ox:x∈O:=⟨⟨vx,nx⟩,by rw [z0];exact dp,by rw [z1];exact dp⟩
 have inc: (O:Set E)⊆U:=fun z h=>vu h.1.1
 have eqn(z:E)(hz:z∈O)(ha:0<z 0)(hb:0<z 1):X z=G ((z 0,z 1),L (z 2,z 3)):=ne hz.1.2 ha hb
 have move(z:E)(hz:z∈O)(hB:gncActualFourQuadrantBoostCL a z∈O)(ha:0<z 0)(hb:0<z 1):
   X (gncActualFourQuadrantBoostCL a z)=H.flow.eval T (X z):=by
   let F:=gncActualFourQuadrantBoostCL a
   have val:F z 0=a*z 0 ∧ F z 1=z 1/a ∧ F z 2=z 2 ∧ F z 3=z 3:=by
     rw [show F z=gncActualFourQuadrantBoost a z from gnc_actual_four_quadrant_boost_is_same_linear_map a z]
     exact gnc_actual_four_quadrant_boost_reads_all_coordinates a z
   obtain ⟨v0,v1,v2,v3⟩:=val
   have ap:=zero_lt_one.trans ag
   have h₀:0<F z 0:=v0.symm ▸ mul_pos ap ha
   have h₁:0<F z 1:=v1.symm ▸ div_pos hb ap
   have p:(z 0,z 1)∈truePositiveNormalSquare d:=⟨⟨ha,hz.2.1⟩,hb,hz.2.2⟩
   have pp:(a*z 0,z 1/a)∈truePositiveNormalSquare d:=⟨⟨mul_pos ap ha,v0 ▸ hB.2.1⟩,div_pos hb ap,v1 ▸ hB.2.2⟩
   rw [eqn z hz ha hb,eqn _ hB h₀ h₁]; change G ((F z 0,F z 1),L (F z 2,F z 3))=_
   rw [v0,v1,v2,v3];exact (ret _ p pp _).symm
 have sm:∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) O ∧ ContDiffOn ℝ ∞ (fun z=>f z i j) O:=
   fun i j=>⟨((smooth i j).1).mono inc,((smooth i j).2).mono inc⟩
 refine ⟨O,g,f,ox,sm,fun z h=>neg z (inc h),?_,norms,screen,?_,c,cp,?_⟩
 · intro z hz a b
   obtain ⟨rk,doc,gr,em⟩:=physical z (inc hz) a b
   exact ⟨rk,doc,eqn z hz a b,gr,em⟩
 · intro K kc sub ax
   apply the_actual_physical_return_on_the_true_open_wedge_of_an_arbitrary_final_material_writer_controls_both_tensors_to_every_native_order_in_its_same_real_coordinates H X T κ a ag O g f sm _ move K kc sub ax
   intro z h a b;obtain ⟨rk,_,gr,em⟩:=physical z (inc h) a b;exact ⟨rk,gr,em⟩
 · intro z h a b s;obtain ⟨n,_,v⟩:=cur z h.1.1 a b s;exact ⟨n,v⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_literal_one_sided_event_reading_and_true_return_of_the_original_counted_chart_give_its_two_field_rindler_model_and_all_time_level_curvatures
