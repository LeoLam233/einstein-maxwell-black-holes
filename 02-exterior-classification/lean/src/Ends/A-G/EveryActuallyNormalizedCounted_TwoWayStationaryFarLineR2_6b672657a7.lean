import C30RSeatEndsTheLiteralLogarithmicInverseOfTheCountedOrdinaryReferenceProducesOneSpacetimeRadiusOnItsEntireSaturatedDeepEndWithTrueClosedTailsAndTheSameGaussianWriterAtAllTimesR3
import C30RSeatEndsANegativeGravityOnTheSameNormalizedOrdinaryGaussianEndForcesItsOwnPhysicalSpacetimeRadiusToHaveTimelikeGradientOnOneWholeDeepAngularCollarAtAllTimes
import C30RSeatEndsTwoWayCommunicationRulesOutAnEverywhereTimelikeInwardOriginalRadiusOnAnyGenuineCofinalClosedTailOfTheSameCountedEndWithNoArtificialExtensionOfItsSpacetimeMetric
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]




/-- Negative surface gravity is ruled out by causal accessibility of the
actual exterior. The test scalar is the very logarithmic chart radius on
the saturated normal collar cut out from this counted material sheet. -/
theorem the_actual_normalized_surface_gravity_on_this_counted_original_ordinary_horizon_component_is_nonnegative
 {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)
 (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T κ:ℝ)(tp:0<T)
 (ch:ChartedSpace (ℝ×ℝ) ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
 (t:ℝ)(tt:t∈Ioo (0:ℝ) D.a)
 (target:e.target=Ioi (-Real.log t)×ˢ(univ:Set ↥c.val))
 (closed:∀a,-Real.log t<a→IsClosed {q|q∈e.source ∧ a≤(e q).1})
 (read:∀a,-Real.log t<a→∀y:↥c.val,∃v:↥(Ioo (0:ℝ) D.a),
    v.val=Real.exp (-a) ∧ e.symm (a,y)=D.b (v,y))
 (x:H.FarLabel)(away:H.actualTailQuotient x∉e.source):
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 (∀v:↥(Ioo (0:ℝ) D.a)×↥c.val,∃h:J v.1.val (0,v.2)∈H.outside,
   D.b v=H.actualOrbitProjection ⟨J v.1.val (0,v.2),h⟩)→0≤κ:=by
 classical
 intro Q J base
 by_contra! neg
 have original:=model
 obtain ⟨jets,man,account,room,onAxis,us,ub,edge,ps,vs,rank,metric,pos,fut,normal,motion,side,half,ε,ep,flight⟩:=original
 have flow:∀r∈Ioo (0:ℝ) ε,∀w:ℝ×↥c.val,∀s,J r (w.1+s,D.P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w):=by
   intro r hr w s;exact (flight r ⟨(neg_lt_zero.mpr ep).trans hr.1,hr.2⟩ w).2.1 s
 obtain ⟨r₀,rp,ρ,A,coord,deep⟩:=the_counted_logarithmic_inverse_and_its_own_zero_time_material_writer_supply_an_invariant_true_spacetime_radius_on_the_whole_saturated_deep_product R c D e t tt.1 tt.2 target closed read J base up ε ep flow x away
 obtain ⟨v,vp,vr,all⟩:=a_negative_constant_gravity_of_this_actual_periodic_normalized_ordinary_end_makes_its_single_material_radius_timelike_on_one_whole_uniform_angular_collar_for_all_times R c up T κ tp neg D ch u V N model ρ r₀ rp coord
 let b:=v/2
 let d:=b/2
 have bp:0<b:=half_pos vp
 have bv:b<v:=half_lt_self vp
 have dp:0<d:=half_pos bp
 have db:d<b:=half_lt_self bp
 obtain ⟨op,doc,closed',far,into,out⟩:=deep b ⟨bp,bv.trans_le vr⟩
 have smooth:ContMDiffOn STModel RModel 1 ρ (A b):=by
   intro z hz
   obtain ⟨r,rr,s,y,rfl⟩:=out z hz
   exact ((all r ⟨rr.1,rr.2.trans bv⟩ s y).1.of_le (by simp)).contMDiffWithinAt
 obtain ⟨l,cl⟩:=c.property
 let y:↥c.val:=⟨l,cl ▸ mem_connectedComponent⟩
 let a:=d/6
 have ap:0<a:=by dsimp [a];linarith
 have ad:a<d/3:=by dsimp [a];linarith
 have ab:a<b:=by dsimp [a,d];linarith
 have tiny:∃p∈A b,ρ p<d/3:=⟨J a (0,y),into a ⟨ap,ab⟩ 0 y,(coord a ⟨ap,(ab.trans bv).trans_le vr⟩ 0 y).trans_lt ad⟩
 exact the_original_DOC_does_not_admit_a_timelike_inward_radius_on_the_whole_deep_side_of_a_named_open_end_disjoint_from_a_true_stationary_far_orbit H (A b) op doc ρ d dp smooth (closed' d ⟨dp,db⟩) x.val x.property far tiny (by
   intro z hz low
   obtain ⟨r,rr,s,y,rfl⟩:=out z hz
   exact (all r ⟨rr.1,rr.2.trans bv⟩ s y).2)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_normalized_surface_gravity_on_this_counted_original_ordinary_horizon_component_is_nonnegative
