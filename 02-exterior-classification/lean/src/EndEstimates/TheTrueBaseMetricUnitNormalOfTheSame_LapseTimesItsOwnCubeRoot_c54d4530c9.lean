import C30RTod6UnequalPositiveUnits
import C30RSeatHorizontalBaseGeometry
import TOD4_GRAPH_ACTUAL_TILTED_PHYSICAL_NORMAL_UNIT
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix ClassificationInput Tod4 Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic Tod3.Recovery
open scoped BigOperators Matrix Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {H:ClassificationInput (M:=M) (S:=S)}

/-- The bilinear reading commutes with the very same two unequal rulers,
including on vectors which mix the angular sheet and either normal. -/
theorem c30rTod6_the_true_regular_frame_reads_both_slots_of_the_physical_field_in_the_same_original_material_event
 (B:MetricField M)(X:E→M)(μ ν:ℝ)(z u v:E):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let J: E→L[ℝ] TVec (X (F z)):=(mfderiv NativeSpaceTimeModel STModel X (F z)).comp F
 let G:=c30rTod6TrueScaledRegularPull μ ν (restMassActualNativeSpacetimeTensorPull X B)
 chartB G z u v=B (X (F z)) (J u) (J v):=by
 intro F J G
 let b:=restMassActualNativeSpacetimeTensorPull X B
 have r(i j:Ix4):chartB G z (eAxis i) (eAxis j)=chartB b (F z) (F (eAxis i)) (F (eAxis j)):=by
  rw [chartB_axes];rfl
 have native(a c:E): chartB b (F z) a c=B (X (F z)) (mfderiv NativeSpaceTimeModel STModel X (F z) a) (mfderiv NativeSpaceTimeModel STModel X (F z) c):=by
  let D:E→L[ℝ]TVec (X (F z)):=mfderiv NativeSpaceTimeModel STModel X (F z)
  change chartB b (F z) a c=B (X (F z)) (D a) (D c)
  rw [←sum_smul_eAxis a,←sum_smul_eAxis c]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,chartB_axes]
  rfl
 have e(i j:Ix4):chartB G z (eAxis i) (eAxis j)=B (X (F z)) (J (eAxis i)) (J (eAxis j)):=
  (r i j).trans (native _ _)
 rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
 simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,e]

/-- Both graph normals are fixed physically: the projective base uses the
same tangent plane and future orientation as the sharp solution. In
particular the original stationary field is not normalized a second time. -/
theorem c30rTod6_at_a_true_material_event_the_actual_base_unit_normal_is_the_conformally_rescaled_sharp_normal_and_reads_the_same_physical_lapse
 (Q:ActualNormalizedErnstPotentials H)(s:ℝ)(x:M)(N:TVec x)
 (good:0<c30rGlobalL Q s x)(unit:c30rGlobalSharpTensor Q s x N N= -1):
 let L:=c30rGlobalL Q s x
 let n:=L^(-(1/3):ℝ) • N
 c30rGlobalBaseTensor Q s x n n= -1 ∧
 (∀v:TVec x,c30rGlobalSharpTensor Q s x N v=0→c30rGlobalBaseTensor Q s x n v=0) ∧
 (0< L^(-(1/3):ℝ)) ∧
 -c30rGlobalBaseTensor Q s x n (H.T x)=L^(1/3:ℝ)*(-c30rGlobalSharpTensor Q s x N (H.T x)):=by
 intro L n
 let a:=L^(-(1/3):ℝ)
 let b:=L^(-(2/3):ℝ)
 let c:=L^(1/3:ℝ)
 have ap:0<a:=Real.rpow_pos_of_pos good _
 have bp:0<b:=Real.rpow_pos_of_pos good _
 have ab:a*a=b:=by
  change L^(-(1/3):ℝ)*L^(-(1/3):ℝ)=L^(-(2/3):ℝ)
  rw [←Real.rpow_add good];norm_num <;> rfl
 have cb:c*b=a:=by
  change L^(1/3:ℝ)*L^(-(2/3):ℝ)=L^(-(1/3):ℝ)
  rw [←Real.rpow_add good];norm_num <;> rfl
 have eq(v:TVec x):c30rGlobalSharpTensor Q s x N v=b*c30rGlobalBaseTensor Q s x N v:=by
  rw [c30rGlobalSharpIsSameBaseConformal];rfl
 have applyN(v:TVec x):c30rGlobalBaseTensor Q s x n v=a*c30rGlobalBaseTensor Q s x N v:=by
  change c30rGlobalBaseTensor Q s x (a • N) v=_
  simp only [map_smul,_root_.smul_apply,smul_eq_mul]
 refine ⟨?_,?_,ap,?_⟩
 · rw [applyN];change a*(c30rGlobalBaseTensor Q s x N (a • N))= -1
   simp only [map_smul,smul_eq_mul];rw [←mul_assoc,ab,←eq];exact unit
 · intro v h;rw [eq] at h
   rw [applyN,(mul_eq_zero.mp h).resolve_left bp.ne',mul_zero]
 · rw [applyN,eq]
   change -(a*c30rGlobalBaseTensor Q s x N (H.T x))=c*(-(b*c30rGlobalBaseTensor Q s x N (H.T x)))
   rw [←cb];ring

/-- Native receiving entry for a graph in a genuine original positive limb:
only the regular inclusion, actual time generator and positive spacelike
pressure are used to construct the physical base-unit normal and its lapse. -/
theorem c30rTod6_the_actual_positive_regular_chart_of_the_same_sharp_graph_produces_a_true_physical_base_unit_normal_and_exact_stationary_lapse
 (Q:ActualNormalizedErnstPotentials H)(s μ ν:ℝ)(X:E→M)(z K:E)(P:GraphSlopeField):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let x:=X (F z)
 let J:E→L[ℝ]TVec x:=(mfderiv NativeSpaceTimeModel STModel X (F z)).comp F
 let G:=c30rTod6TrueScaledRegularPull μ ν (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s))
 let N:=stationaryGraphNormalCoord G P z
 let n:= (c30rGlobalL Q s x)^(-(1/3):ℝ) • (J N)
 0<c30rGlobalL Q s x→J K=H.T x→(G z).transpose=G z→IsUnit (G z).det→0<stationaryGraphPressure G P z→
 c30rGlobalBaseTensor Q s x n n= -1 ∧
 (∀v:E,chartB G z N v=0→c30rGlobalBaseTensor Q s x n (J v)=0) ∧
 -c30rGlobalBaseTensor Q s x n (H.T x)=(c30rGlobalL Q s x)^(1/3:ℝ)*(-chartB G z N K):=by
 intro F x J G N n good field sym det pos
 have isig:((G z)⁻¹).transpose=(G z)⁻¹:=by rw [Matrix.transpose_nonsing_inv,sym]
 have sharp:chartB G z N N= -1:=actualGraph_written_same_physical_normal_is_unit G P z sym det isig pos
 have pair(u v:E):chartB G z u v=c30rGlobalSharpTensor Q s x (J u) (J v):=
  c30rTod6_the_true_regular_frame_reads_both_slots_of_the_physical_field_in_the_same_original_material_event (c30rGlobalSharpTensor Q s) X μ ν z u v
 obtain ⟨one,orth,_,lapse⟩:=c30rTod6_at_a_true_material_event_the_actual_base_unit_normal_is_the_conformally_rescaled_sharp_normal_and_reads_the_same_physical_lapse Q s x (J N) good ((pair N N).symm.trans sharp)
 refine ⟨one,fun v hv=>orth (J v) ((pair N v).symm.trans hv),?_⟩
 rw [lapse,pair N K,field]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_regular_frame_reads_both_slots_of_the_physical_field_in_the_same_original_material_event
#print axioms EMClassification.C30RSeatEnds.c30rTod6_at_a_true_material_event_the_actual_base_unit_normal_is_the_conformally_rescaled_sharp_normal_and_reads_the_same_physical_lapse
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_positive_regular_chart_of_the_same_sharp_graph_produces_a_true_physical_base_unit_normal_and_exact_stationary_lapse
