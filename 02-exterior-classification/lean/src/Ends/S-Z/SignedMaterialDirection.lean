import C30RSeatEndsEquivariantMaterialGeometry
import TOD6_OTHER_END_ACTUAL_C30R_STATIONARY_DIFFERENTIAL_PRESERVES_ORIGINAL_FUTURE_NULL_TANGENTS_AND_THEIR_EXACT_NORM_R2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- On the whole true swept affine sheet, the *same* geodesic velocity,
including at signed negative times, is a positive multiple of an actual
stationary transport of a correctly oriented original ray. Only the actual
affine reads on that sheet are used; no affine completeness is assumed. -/
theorem the_true_material_velocity_on_the_whole_attained_affine_clock_domain_is_future_null_for_the_correct_original_horizon_orientation
    {X:Type*}(H:ClassificationInput (M:=M) (S:=S))(up:Bool)(P:ℝ→X→X)
    (B:ℝ→X→ℝ×ℝ)(L:X→M×SpaceTimeModel)(pz:∀x,P 0 x=x)(pg:∀s t x,P (s+t) x=P s (P t x))
    (reads:∀s x,ActualAffineRead H (L (P s x)) (H.stationaryPhase (orientedStationaryTime up s) (L x)) (B s x)):
    let Q:=if up then H else H.horizonTimeReverse
    let d:=fun s y=>B s (P (-s) y);let Ω:=SweptAffineSet d
    (∀y,Q.g (L y).1 (L y).2 (L y).2=0 ∧ Q.g (L y).1 (L y).2 (Q.timeDirection (L y).1)<0)→
    ∀w∈Ω,w.1∈H.originalCenteredAffineDomain (L w.2) ∧
      let a:=H.originalCenteredAffinePhase (L w.2) w.1
      Q.g a.1 a.2 a.2=0 ∧ Q.g a.1 a.2 (Q.timeDirection a.1)<0:=by
  intro Q d Ω origin w hw
  obtain ⟨s,r⟩:=hw
  let y:=P (-s) w.2
  have yy:P s y=w.2:=by change P s (P (-s) w.2)=w.2;rw [←pg,add_neg_cancel,pz]
  have start:ActualAffineRead H (L w.2) (Q.stationaryPhase s (L y)) (B s y):=by
    have e:H.stationaryPhase (orientedStationaryTime up s) (L y)=Q.stationaryPhase s (L y):=by cases up <;> rfl
    have a:=reads s y
    rw [yy,e] at a;exact a
  have rt:(B s y).1=w.1:=r
  have dom:=start.1
  rw [rt] at dom
  refine ⟨dom,?_⟩
  have val:=start.2.2
  rw [rt] at val
  rw [val]
  let z:=Q.stationaryPhase s (L y)
  have out:=Q.the_original_stationary_differential_preserves_the_true_future_null_cone_of_every_original_physical_generator_including_its_exact_null_quadratic_equality s (L y).1 (L y).2 ⟨(origin y).1.le,(origin y).2⟩
  have eq:Q.g z.1 z.2 z.2=0:=out.2.trans (origin y).1
  have sig:Q.g z.1 z.2 (Q.timeDirection z.1)<0:=out.1.2
  let c:ℝ:=(B s y).2
  let g:ChartBilinear:=Q.g z.1
  let k:SpaceTimeModel:=z.2
  let T:SpaceTimeModel:=Q.timeDirection z.1
  change g (c • k) (c • k)=0 ∧ g (c • k) T<0
  change g k k=0 at eq
  change g k T<0 at sig
  simp only [map_smul,smul_apply,smul_eq_mul,eq,mul_zero,true_and]
  exact mul_neg_of_pos_of_neg start.2.1 sig
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_material_velocity_on_the_whole_attained_affine_clock_domain_is_future_null_for_the_correct_original_horizon_orientation