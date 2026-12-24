import TOD4_GRAPH_FACE_ACTUAL_SMOOTH_SYMMETRIC_SHRINK_R2
import C30RSeatEndsTheActualOrVirtualAngularZeroSectionOfEveryPositiveReturnRindlerPatchIsTotallyGeodesicForItsOwnSignedMetricAndItsTrueExteriorTimeDirectionIsStrictlyTimelikeR3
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


/-- Off the physical side we symmetrize the chosen smooth representative;
on the closed real wedge the equality with the original metric follows by
density, rather than by claiming that a virtual point belongs to spacetime. -/
def originalFiniteFaceSymmetricRecord (B:Cov2):Cov2:=fun z i j=>(B z i j+B z j i)/2

theorem the_symmetric_part_of_any_smooth_reflected_ambient_tensor_is_still_reflected_and_remains_exact_at_every_closed_wedge_point_of_the_same_symmetric_physical_side
 (B G:Cov2)(p:E)(r:ℝ)(rp:0<r)
 (S:∀i j,ContDiffOn ℝ ∞ (fun z=>B z i j) (Metric.ball p r))
 (inv:actualGraphFaceMetricPull B=B)
 (closed:∀z∈Metric.closedBall p r,0≤z 0→0≤z 1→B z=G z)
 (sym:∀z∈Metric.ball p r,0<z 0→0<z 1→(G z).transpose=G z):
 let Q:=originalFiniteFaceSymmetricRecord B
 (∀z,(Q z).transpose=Q z) ∧ (∀i j,ContDiffOn ℝ ∞ (fun z=>Q z i j) (Metric.ball p r)) ∧
 actualGraphFaceMetricPull Q=Q ∧ ∀z∈Metric.ball p r,0≤z 0→0≤z 1→Q z=G z:=by
 classical
 intro Q
 refine ⟨fun z=>?_,fun i j=>((S i j).add (S j i)).div_const 2,?_,?_⟩
 · ext i j;change (B z j i+B z i j)/2=(B z i j+B z j i)/2;ring
 · funext z;ext i j
   have read(i j:Ix4):actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*B (actualGraphSpacetimeFaceReflect z) i j=B z i j:=
     congrArg (fun T:Cov2=>T z i j) inv
   have h:=read j i;rw [mul_comm (actualGraphFaceMetricSign j) (actualGraphFaceMetricSign i)] at h
   change actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*((B (actualGraphSpacetimeFaceReflect z) i j+B (actualGraphSpacetimeFaceReflect z) j i)/2)=(B z i j+B z j i)/2
   rw [←read i j,←h];ring
 · intro z hz z0 z1
   let U:=Metric.ball p r∩{z:E|0<z 0∧0<z 1}
   have near:z∈closure U:=the_two_positive_normal_coordinates_are_dense_in_the_genuine_closed_quadrant_of_each_open_room (Metric.ball p r) Metric.isOpen_ball z hz z0 z1
   letI:(𝓝[U] z).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp near
   have inc:∀ᶠ w in 𝓝[U] z,w∈U:=self_mem_nhdsWithin
   have eq(i j:Ix4):B z i j=B z j i:=by
     have tc(a b:Ix4):Tendsto (fun w=>B w a b) (𝓝[U] z) (𝓝 (B z a b)):=((S a b).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
     apply tendsto_nhds_unique_of_eventuallyEq (tc i j) (tc j i)
     filter_upwards [inc] with w hw
     have g:=closed w (Metric.ball_subset_closedBall hw.1) hw.2.1.le hw.2.2.le
     have h:=congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m j i) (sym w hw.1 hw.2.1 hw.2.2)
     change B w i j=B w j i
     rw [g]
     exact h
   have val:=closed z (Metric.ball_subset_closedBall hz) z0 z1
   ext i j
   change (B z i j+B z j i)/2=G z i j
   rw [←eq i j,←val];ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_symmetric_part_of_any_smooth_reflected_ambient_tensor_is_still_reflected_and_remains_exact_at_every_closed_wedge_point_of_the_same_symmetric_physical_side
