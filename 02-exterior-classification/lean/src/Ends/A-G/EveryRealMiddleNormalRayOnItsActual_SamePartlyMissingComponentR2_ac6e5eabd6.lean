import C30RSeatEndsTheCanonicalSpacetimeExponentialAtEveryTrueSignedMaterialMiddlePointRespectsTheEntireActualStationaryActionAndTheFixedAngularPeriodActsDiagonallyOnBothFiniteAxesR3
import C30RSeatEndsTheSameObservedMiddleNormalsOfAnActualPartlyMissingEndGiveItsUniformPhysicalFutureLogStripsInTheOriginalNormalExponentialAtThoseExactMarkedAnglesR3
import C30RSeatEndsTheActualFixedAngularPeriodPropagatesThePhysicalLogarithmicComparisonItsChronologyAndTheSameBalancedSpacetimeReadingFromOneFiniteStripToEveryHeightR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
/-- The compact middle may have a boundary and need not be a whole
angular component. Its own old marks and their scaled null vectors
supply the physical statements; no extra exterior or chronology field
is passed in at arbitrary log ratios. -/
theorem the_measured_normals_on_the_actual_compact_middle_of_a_partly_missing_end_have_the_true_ordered_exterior_cylinder_for_all_logarithmic_times_with_their_same_old_angular_labels
 (H:ClassificationInput (M:=M) (S:=S))(K:Set H.originalPhysicalSeparatedDoubleSurface)(kc:IsCompact K)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
 (reads:∀m∈K,SameOriginalMaterialObserverLegReading H B h m)
 (T a:ℝ)(gt:1<a)(ret:∀m∈K,H.flow.eval T m.val.point=m.val.point ∧
   H.framePush T m.val.point ((B m).gaugedOutgoing (h m))=a • (B m).gaugedOutgoing (h m) ∧
   H.framePush T m.val.point ((B m).gaugedIncoming (h m))=a⁻¹ • (B m).gaugedIncoming (h m)):
 let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
 let phase:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
 let J:=fun (r t:ℝ)(m:X)=>H.actualExpBase (phase m (r*Real.exp t) (r*Real.exp (-t)))
 ∃δ>0,∀r∈Ioo (0:ℝ) δ,∀m∈K,
  (∀t:ℝ,(∃p,H.Flight 1 (phase m (r*Real.exp t) (r*Real.exp (-t))) p) ∧ J r t m∈H.outside ∧
      J r (t+Real.log a) m=H.flow.eval T (J r t m)) ∧
    ∀s t:ℝ,s<t→Chronological H.g H.timeDirection (J r s m) (J r t m):=by
 intro X q phase J
 let L:=Real.log a
 have ap:0<a:=zero_lt_one.trans gt
 have lp:0<L:=Real.log_pos gt
 have ep:Real.exp L=a:=Real.exp_log ap
 obtain ⟨δ,dp,strip⟩:=a_compact_selection_of_the_same_observed_original_normal_legs_supplies_its_own_uniform_true_flights_and_physical_future_log_segments_over_every_fixed_bounded_strip H K kc B h reads 0 (L+1)
 refine ⟨δ,dp,?_⟩
 intro r hr m hm
 obtain ⟨point,legs⟩:=ret m hm
 have law:=the_actual_positive_angular_return_on_one_reached_original_mark_moves_its_entire_signed_normal_exponential_by_the_measured_reciprocal_scale H B h m T a point legs
 have ea(t:ℝ):r*Real.exp (t+L)=a*(r*Real.exp t):=by rw [Real.exp_add,ep];ring
 have eb(t:ℝ):r*Real.exp (-(t+L))=a⁻¹*(r*Real.exp (-t)):=by rw [neg_add,Real.exp_add,Real.exp_neg L,ep];ring
 have move(t:ℝ):J r (t+L) m=H.flow.eval T (J r t m):=by
   change H.actualExpBase (phase m (r*Real.exp (t+L)) (r*Real.exp (-(t+L))))=_
   rw [ea,eb];exact (law (r*Real.exp t) (r*Real.exp (-t))).2
 let Fly:=fun t:ℝ=> ∃p,H.Flight 1 (phase m (r*Real.exp t) (r*Real.exp (-t))) p
 have per:Function.Periodic Fly L:=by
   intro t;apply propext
   dsimp only [Fly];rw [ea,eb];exact (law _ _).1
 have traced:=strip r hr m hm
 have win(t:ℝ)(ht:t∈Icc 0 L):J r t m∈H.outside ∧ ∀s:ℝ,0<s→s≤1→Chronological H.g H.timeDirection (J r t m) (J r (t+s) m):=by
   refine ⟨(traced.1 t ⟨ht.1,by linarith [ht.2]⟩).2,?_⟩
   intro s sp se;exact traced.2 t (t+s) ht.1 (by linarith) (by linarith [ht.2])
 obtain ⟨outside,order⟩:=a_true_compact_strip_of_the_original_normal_logarithm_and_its_genuine_signed_stationary_period_order_its_whole_fibre_and_keep_it_in_the_original_exterior H T L lp (fun t=>J r t m) move win
 refine ⟨?_,order⟩
 intro t
 obtain ⟨u,hu,equal⟩:=per.exists_mem_Ico₀ lp t
 have flights:Fly u:=(traced.1 u ⟨hu.1,by linarith [hu.2]⟩).1
 exact ⟨Eq.mpr equal flights,outside t,move t⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_measured_normals_on_the_actual_compact_middle_of_a_partly_missing_end_have_the_true_ordered_exterior_cylinder_for_all_logarithmic_times_with_their_same_old_angular_labels
