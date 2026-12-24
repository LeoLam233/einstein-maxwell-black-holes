import C30RSeatEndsAStationaryIsometryOfTheTrueFiberMetricPreservesTheActualPathLengthAndIntrinsicDistanceWithoutAssumingMetricIsometryR2
import Mathlib.Topology.Connected.Clopen
open Set Filter Function Manifold Metric MeasureTheory Bundle
open scoped Manifold Bundle Topology ContDiff ENNReal NNReal
namespace EMClassification.C30RSeatEnds
noncomputable section

private theorem extended_distance_is_finite_on_a_preconnected_space_of_actual_labels
    {X:Type*}[EMetricSpace X][PreconnectedSpace X](x y:X):edist x y≠⊤:=by
  let F:=Metric.eball x ⊤
  have openF:IsOpen F:=Metric.isOpen_eball
  have closedF:IsClosed F:=by
    apply isOpen_compl_iff.mp
    apply EMetric.isOpen_iff.mpr
    intro z hz
    refine ⟨1,zero_lt_one,?_⟩
    intro k near can
    apply hz
    have old:edist k x<⊤:=can
    have small:edist z k<⊤:=((Metric.mem_eball'.mp near).trans ENNReal.one_lt_top)
    exact (edist_triangle z k x).trans_lt (ENNReal.add_lt_top.mpr ⟨small,old⟩)
  have all:F=univ:=(show IsClopen F from ⟨closedF,openF⟩).eq_univ ⟨x,Metric.mem_eball_self (by simp)⟩
  have h:y∈F:=all.symm ▸ mem_univ y
  exact (Metric.mem_eball'.mp h).ne

variable {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y]
variable {X:Type*}[TopologicalSpace X][ChartedSpace Y X][IsManifold 𝓘(ℝ,Y) 1 X][T3Space X]
local notation "I" => 𝓘(ℝ,Y)

/-- The metric on a particular connected component uses its original
topology. Its values are the finite restriction of the actual global
Riemannian extended distance. This does not require that the whole
separated edge itself be connected. -/
abbrev nativeConnectedAngularMetric
    (g:ContinuousRiemannianMetric Y (TangentSpace I : X→Type _))
    (K:Set X)(pre:IsPreconnected K):MetricSpace K:=by
  letI :RiemannianBundle (TangentSpace I : X→Type _):=⟨g.toRiemannianMetric⟩
  letI :EMetricSpace X:=EMetricSpace.ofRiemannianMetric I X
  letI :PreconnectedSpace K:=Subtype.preconnectedSpace pre
  exact EMetricSpace.toMetricSpace (extended_distance_is_finite_on_a_preconnected_space_of_actual_labels (X:=K))

theorem the_original_time_group_of_a_smooth_positive_angular_metric_acts_by_actual_intrinsic_distance_isometries_on_each_invariant_connected_component
    (g:ContinuousRiemannianMetric Y (TangentSpace I : X→Type _))
    (P:ℝ→X→X)(group:∀s t x,P (s+t) x=P s (P t x))(zero:∀x,P 0 x=x)
    (reg:∀s,ContMDiff I I 1 (P s))
    (tensor:∀s x v,g.inner (P s x) (mfderiv I I (P s) x v) (mfderiv I I (P s) x v)=g.inner x v v)
    (K:Set X)(pre:IsPreconnected K)(invar:∀s (x:K),P s x.val∈K):
    letI :MetricSpace K:=nativeConnectedAngularMetric g K pre
    ∀s,Isometry (fun x:K=>(⟨P s x.val,invar s x⟩:K)):=by
  classical
  letI :RiemannianBundle (TangentSpace I : X→Type _):=⟨g.toRiemannianMetric⟩
  have iso:=(a_smooth_stationary_group_preserving_the_true_inner_product_on_actual_tangent_spaces_preserves_all_its_native_path_lengths_and_the_induced_intrinsic_edistance g P group zero reg tensor).2
  intro s x y
  change riemannianEDist I (P s x.val) (P s y.val)=riemannianEDist I x.val y.val
  exact iso s x.val y.val

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_time_group_of_a_smooth_positive_angular_metric_acts_by_actual_intrinsic_distance_isometries_on_each_invariant_connected_component
