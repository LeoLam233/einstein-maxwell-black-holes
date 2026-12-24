import C30RSeatEndsBothActualSpacetimeTensorsInTheSameTrueRindlerRoomExtendThroughItsOppositeQuadrantWithTheirOwnPreciseNormalComponentSignsWithoutAddingAnyOppositePointToTheDOC
open Set Filter Function Metric TopologicalSpace Matrix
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


def originalFiniteFaceAlternatingRecord (B:Cov2):Cov2:=fun z i j=>(B z i j-B z j i)/2

theorem the_alternating_part_of_the_same_signed_four_dimensional_field_keeps_its_true_double_normal_reflection_and_full_physical_two_form_at_the_closed_wedge
 (B G:Cov2)(O:Opens E)
 (S:∀i j,ContDiffOn ℝ ∞ (fun z=>B z i j) (O:Set E))
 (inv:actualGraphFaceMetricPull B=B)
 (closed:∀z∈(O:Set E),0≤z 0→0≤z 1→B z=G z)
 (sym:∀z∈(O:Set E),0<z 0→0<z 1→(G z).transpose= -G z):
 let Q:=originalFiniteFaceAlternatingRecord B
 (∀z,(Q z).transpose= -Q z) ∧ (∀i j,ContDiffOn ℝ ∞ (fun z=>Q z i j) (O:Set E)) ∧
 actualGraphFaceMetricPull Q=Q ∧ ∀z∈(O:Set E),0≤z 0→0≤z 1→Q z=G z:=by
 classical
 intro Q
 refine ⟨fun z=>?_,fun i j=>((S i j).sub (S j i)).div_const 2,?_,?_⟩
 · ext i j;change (B z j i-B z i j)/2= -((B z i j-B z j i)/2);ring
 · funext z;ext i j
   have read(i j:Ix4):actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*B (actualGraphSpacetimeFaceReflect z) i j=B z i j:=
     congrArg (fun T:Cov2=>T z i j) inv
   have h:=read j i;rw [mul_comm (actualGraphFaceMetricSign j) (actualGraphFaceMetricSign i)] at h
   change actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*((B (actualGraphSpacetimeFaceReflect z) i j-B (actualGraphSpacetimeFaceReflect z) j i)/2)=(B z i j-B z j i)/2
   rw [←read i j,←h];ring
 · intro z hz z0 z1
   let U:=(O:Set E)∩{z:E|0<z 0∧0<z 1}
   have near:z∈closure U:=the_two_positive_normal_coordinates_are_dense_in_the_genuine_closed_quadrant_of_each_open_room (O:Set E) O.isOpen z hz z0 z1
   letI:(𝓝[U] z).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp near
   have inc:∀ᶠ w in 𝓝[U] z,w∈U:=self_mem_nhdsWithin
   have eq(i j:Ix4):B z i j= -B z j i:=by
     have tc(a b:Ix4):Tendsto (fun w=>B w a b) (𝓝[U] z) (𝓝 (B z a b)):=((S a b).contDiffAt (O.isOpen.mem_nhds hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
     apply tendsto_nhds_unique_of_eventuallyEq (tc i j) (tc j i).neg
     filter_upwards [inc] with w hw
     have g:=closed w hw.1 hw.2.1.le hw.2.2.le
     have h:=congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m j i) (sym w hw.1 hw.2.1 hw.2.2)
     change B w i j= -B w j i
     rw [g]
     exact h
   have val:=closed z hz z0 z1
   ext i j
   change (B z i j-B z j i)/2=G z i j
   rw [←val];linarith only [eq i j]

theorem the_actual_original_Faraday_two_form_has_a_genuinely_alternating_smooth_invariant_signed_extension_with_all_its_own_physical_values_on_the_exterior_and_its_double_normal_image
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 (κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')(A:OriginalCountedPhysicalRindlerPatch H G κ i)
 (ret:∀p∈truePositiveNormalSquare d,(a*p.1,p.2/a)∈truePositiveNormalSquare d→∀y,
    H.flow.eval T (G (p,y))=G ((a*p.1,p.2/a),y)):
 let x:=c30rTod5LiftArmScreen (A.θ i)
 let Fₑ:=originalFiniteFaceAlternatingRecord (actualFaceNullBlendedMetric A.f)
 ∃U:Opens E,x∈U ∧ (U:Set E)⊆A.O ∧ MapsTo actualFaceReflectLinear U U ∧
 (∀z,(Fₑ z).transpose= -Fₑ z) ∧ (∀k l,ContDiffOn ℝ ∞ (fun z=>Fₑ z k l) U) ∧
 actualGraphFaceMetricPull Fₑ=Fₑ ∧ (∀z∈U,0≤z 0→0≤z 1→Fₑ z=A.f z) ∧
 (∀z∈U,0<z 0→0<z 1→Fₑ z=restMassActualNativeSpacetimeTensorPull A.X H.F z) ∧
 (∀z∈U,z 0≤0→z 1≤0→∀k l,Fₑ z k l=actualGraphFaceMetricSign k*actualGraphFaceMetricSign l*A.f (actualFaceReflectLinear z) k l):=by
 classical
 intro x Fₑ
 obtain ⟨U,ux,sub,rev,sm,_,inv,closed,pos,neg⟩:=both_literal_spacetime_fields_in_the_same_genuine_positive_material_room_admit_one_common_smooth_signed_double_normal_extension_with_the_exact_opposite_quadrant_component_signs H G κ T a d gt dp i A ret
 let B:=actualFaceNullBlendedMetric A.f
 have alt(z:E)(hz:z∈U)(p:0<z 0)(q:0<z 1):(A.f z).transpose= -A.f z:=by
   rw [(A.positive_room z (sub hz) p q).2.2.2.2]
   ext k l
   let v:=mfderiv STModel STModel A.X z (eAxis k)
   let w:=mfderiv STModel STModel A.X z (eAxis l)
   have Z:=H.F_alt (A.X z) (v+w)
   change H.F (A.X z) (v+w) (v+w)=0 at Z
   rw [map_add] at Z
   simp only [_root_.add_apply,map_add] at Z
   change H.F (A.X z) w v= -(H.F (A.X z) v w)
   linarith only [Z,H.F_alt (A.X z) v,H.F_alt (A.X z) w]
 obtain ⟨anti,fs,ri,read⟩:=the_alternating_part_of_the_same_signed_four_dimensional_field_keeps_its_true_double_normal_reflection_and_full_physical_two_form_at_the_closed_wedge B A.f U (fun k l=>(sm k l).2) inv (fun z h z0 z1=>(closed z h z0 z1).2) alt
 refine ⟨U,ux,sub,rev,anti,fs,ri,read,?_,?_⟩
 · intro z hz z0 z1
   exact (read z hz z0.le z1.le).trans (A.positive_room z (sub hz) z0 z1).2.2.2.2
 · intro z hz z0 z1 k l
   have j0:0≤actualFaceReflectLinear z 0:=by rw [actualFaceReflectLinear_slot];change 0≤(-1:ℝ)*z 0;linarith
   have j1:0≤actualFaceReflectLinear z 1:=by rw [actualFaceReflectLinear_slot];change 0≤(-1:ℝ)*z 1;linarith
   have pe:=congrArg (fun V:Cov2=>V z k l) ri
   change actualGraphFaceMetricSign k*actualGraphFaceMetricSign l*Fₑ (actualGraphSpacetimeFaceReflect z) k l=Fₑ z k l at pe
   rw [←actualFaceReflectLinear_reads_same] at pe
   exact pe.symm.trans (congrArg (fun m:Matrix Ix4 Ix4 ℝ=>actualGraphFaceMetricSign k*actualGraphFaceMetricSign l*m k l) (read _ (rev hz) j0 j1))

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_alternating_part_of_the_same_signed_four_dimensional_field_keeps_its_true_double_normal_reflection_and_full_physical_two_form_at_the_closed_wedge
#print axioms EMClassification.C30RSeatEnds.the_actual_original_Faraday_two_form_has_a_genuinely_alternating_smooth_invariant_signed_extension_with_all_its_own_physical_values_on_the_exterior_and_its_double_normal_image
