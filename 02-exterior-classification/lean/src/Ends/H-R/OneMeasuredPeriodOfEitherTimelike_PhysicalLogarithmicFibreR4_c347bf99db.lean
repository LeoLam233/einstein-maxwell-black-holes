import C30RSeatEndsASmoothTimelikePhysicalLogarithmMeetsTheOriginalAcausalSectionAtOnlyOneHeightEvenWhenTheNativeClockOrientationIsNotSpecifiedR2
import C30RSeatEndsOneTrueStationaryTranslationOfASignedPhysicalGaussianRoomCarriesItsFullRankAndAllComponentsOfTheOriginalMetricAndMaxwellTensorR3
import Mathlib.Algebra.Field.Periodic
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The physical timelike norm on the original Fermi chart need only be
checked over a single measured period: the original period isometry
propagates both smoothness and the *same* physical squared norm to every
log height, before testing the actual acausal S1. The section itself is
not asserted to be invariant under this translation. -/
theorem the_true_stationary_period_propagates_an_unoriented_regular_timelike_logarithmic_arc_to_every_height_where_the_same_original_acausal_section_can_cut_it_only_once
 (H:ClassificationInput (M:=M) (S:=S))(c:ℝ→M)(T L:ℝ)(lp:0<L)
 (move:∀t:ℝ,c (t+L)=H.flow.eval T (c t))
 (measured:∀t∈Icc 0 L,ContMDiffAt RModel STModel ∞ c t ∧ H.g (c t) (velocity c t) (velocity c t)<0)
 (S₁:Set H.outside)(ac:∀x y:H.outside,x∈S₁→y∈S₁→CausalIn H.g H.timeDirection H.outside x y→x=y):
 ∀s t:ℝ,c s∈closure ((Subtype.val:H.outside→M) '' S₁)→c t∈closure ((Subtype.val:H.outside→M) '' S₁)→s=t:=by
 let Q:=fun t:ℝ=>PhysicalPullbackAt H.g c t (1:ℝ) 1
 let Good:=fun t:ℝ=>PhysicalRegularAt c t ∧ Q t<0
 have inj(t:ℝ)(ng:Q t<0):Injective (mfderiv RModel STModel c t):=by
   let D:ℝ→L[ℝ]TangentSpace STModel (c t):=mfderiv RModel STModel c t
   change Injective D
   have ne:D (1:ℝ)≠0:=by
     intro v
     change H.g (c t) (D (1:ℝ)) (D (1:ℝ))<0 at ng
     rw [v,map_zero] at ng
     exact lt_irrefl _ ng
   have scal(s:ℝ):D s=s • D (1:ℝ):=by rw [←map_smul,smul_eq_mul,mul_one]
   intro u v same
   have zero:D (u-v)=0:=by rw [map_sub];exact sub_eq_zero.mpr same
   rw [scal] at zero
   exact sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right ne)
 have period:Function.Periodic Good L:=by
   intro t;apply propext
   have transfer:=a_physical_written_period_preserves_smooth_full_rank_in_both_directions_and_at_each_regular_point_preserves_the_genuine_metric_and_Maxwell_rows H c L T t (Eventually.of_forall move)
   constructor
   · rintro ⟨reg,neg⟩
     have base:=transfer.1.mp reg
     have eq:Q (t+L)=Q t:=(transfer.2 base 1 1).1
     exact ⟨base,eq ▸ neg⟩
   · rintro ⟨reg,neg⟩
     have eq:Q (t+L)=Q t:=(transfer.2 reg 1 1).1
     exact ⟨transfer.1.mpr reg,eq.symm ▸ neg⟩
 have all(t:ℝ):Good t:=by
   obtain ⟨u,hu,same⟩:=period.exists_mem_Ico₀ lp t
   obtain ⟨sm,neg⟩:=measured u ⟨hu.1,hu.2.le⟩
   exact Eq.mpr same ⟨⟨sm,inj u neg⟩,neg⟩
 exact an_original_acausal_sections_closed_physical_image_has_at_most_one_height_on_an_actual_unoriented_smooth_timelike_fibre H c S₁ ac (fun t=>(all t).1.1) (fun t=>(all t).2)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_stationary_period_propagates_an_unoriented_regular_timelike_logarithmic_arc_to_every_height_where_the_same_original_acausal_section_can_cut_it_only_once
