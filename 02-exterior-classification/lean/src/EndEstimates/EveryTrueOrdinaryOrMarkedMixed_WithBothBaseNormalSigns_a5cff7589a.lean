import C30RTod6TheActualUncutGaussianAndMarkedPositiveRindlerClocksGiveTheClosedParameterLapseOnTrueFixedSpheresForBothOrdinaryOrientationsAndBothMixedEnds
import C30RTod6OneOriginalPositiveAngularBodyHasAFinitePhysicalComparisonBookAndASingleFixedRadiusBeforeChoosingAnyFamilyOfMaximalRootsOrTheirTrueNativeDoubles
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₀"=>Icc (0:ℝ) 1
universe uT
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S][TopologicalSpace C]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}


def c30rTod6TheSameOriginalPositiveEndSuppliesItsParametricAngularProofBook
 {Y:Type*}[TopologicalSpace Y](Qe:ActualNormalizedErnstPotentials H)(N:RestActualOriginalPhysicalEndReceipt H τ)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(act:StationaryFlow Y)
 (k:↥I₀×Y→OpenPartialHomeomorph Y Ω)(X:↥I₀×Y→E→M)(κ μ ν B σ lo:ℝ):Prop:=
 (∀i:↥I₀×Y,c30rTod6EveryRegisteredSmoothPhysicalMeridianGraphHasTheFixedSphereLapseOfItsOwnNativeRoot.{uT,_,_,_} Qe N e (k i) act (X i) κ μ ν B σ lo ((k i) i.2) i.1.val) ∧
 ∀η buffer:ℝ,0<η→0<buffer→
 ∃(J:Finset (↥I₀×Y))(ε b d:↥I₀×Y→ℝ)(width:ℝ),
 0<width ∧ width<buffer ∧
 (∀i∈J,0<ε i ∧ 0<b i ∧ width≤d i ∧
   c30rTod6ThisActualFixedPositiveComparisonSphereAppliesToAllNativeCompactRootData.{uT,_,_,_} Qe N e (k i) act (X i) κ μ ν B σ lo ((k i) i.2) i.1.val (ε i) η (b i) (d i)) ∧
 (∀s∈I₀,∀y:Y,∃i∈J,y∈(k i).source ∧ (s,(k i) y)∈closedBall (i.1.val,(k i) i.2) (b i))

private theorem assembleEnd {Y:Type*}[TopologicalSpace Y][CompactSpace Y]
 (Qe:ActualNormalizedErnstPotentials H)(N:RestActualOriginalPhysicalEndReceipt H τ)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(act:StationaryFlow Y)
 (k:↥I₀×Y→OpenPartialHomeomorph Y Ω)(X:↥I₀×Y→E→M)(κ μ ν B σ lo:ℝ)
 (atCentre:∀i:↥I₀×Y,i.2∈(k i).source)
 (eachPrice:∀i:↥I₀×Y,c30rTod6TheActualClosedParameterMeridianOfNativeRootsPaysItsOwnUniformFixedRadiusLapse.{uT,_,_,_} Qe N e (k i) act (X i) κ μ ν B σ lo ((k i) i.2) i.1.val):
 c30rTod6TheSameOriginalPositiveEndSuppliesItsParametricAngularProofBook.{uT,_,_,_} Qe N e act k X κ μ ν B σ lo:=by
 have keep (i:↥I₀×Y):c30rTod6EveryRegisteredSmoothPhysicalMeridianGraphHasTheFixedSphereLapseOfItsOwnNativeRoot.{uT,_,_,_}
      Qe N e (k i) act (X i) κ μ ν B σ lo ((k i) i.2) i.1.val:=
  c30rTod6_any_named_genuine_maximal_roof_of_the_registered_native_solutions_itself_has_the_same_event_every_smooth_tangent_and_all_late_fixed_sphere_base_lapses Qe N e (k i) act (X i) κ μ ν B σ lo ((k i) i.2) i.1.val ((k i).map_source (atCentre i)) (eachPrice i)
 exact ⟨keep,c30rTod6_the_same_compact_original_positive_end_has_one_finite_actual_angular_cover_and_one_common_radius_before_any_of_its_compact_manifolds_metrics_or_maximal_roots_are_selected Qe N e act k X κ μ ν B σ lo atCentre keep⟩

theorem c30rTod6_one_fixed_comparison_sphere_book_is_chosen_on_the_actual_entire_positive_ordinary_end_in_either_original_time_orientation_before_any_admitted_maximal_roots
 (adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
 (gap:∀q:C30RBase H,c30rOriginalF H (adm.product (0,q)).val<1)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)[CompactSpace ↥c.val]
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:=ch
 let K:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>K.actualExpBase (V w,r • N w)
 let P:=fun z:ℝ×↥c.val=>D.P.eval z.1 z.2
 ∀(e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))(lo:ℝ),
   (∀v>lo,∀w,(adm.product (0,e.symm (v,w))).val=J ((κ/2)*Real.exp (-v)^2) (-((2*v-Real.log (κ/2))/(2*κ)),w))→
 ∀B:ℝ,0≤B→
 c30rTod6TheSameOriginalPositiveEndSuppliesItsParametricAngularProofBook.{uT,_,_,_} Qe adm e D.P (fun i=>chartAt Ω i.2) (fun i=>actualArmSpacetimeRead J κ i.2)
   κ (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ B (if up then 1 else -1) lo:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro K J P e lo event B bp
 refine assembleEnd Qe adm e D.P (fun i=>chartAt Ω i.2) (fun i=>actualArmSpacetimeRead J κ i.2) κ (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ B (if up then 1 else -1) lo (fun i=>mem_chart_source Ω i.2) ?_
 intro i
 exact c30rTod6_the_same_original_ordinary_clock_in_either_time_orientation_itself_gives_all_true_late_compact_roots_their_fixed_sphere_base_lapses_without_a_separate_local_sector adm Qe qa qb qψ gap R c up T tp D ch u V N κ kp model e lo event B i.1.val bp i.1.property i.2

theorem c30rTod6_the_actual_attained_and_nonattained_mixed_ends_both_have_one_closed_parameter_compact_sphere_book_of_base_lapses_with_their_original_mark_and_no_fictitious_corner
 [CompactSpace C]{D:Type*}[TopologicalSpace D](adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
 (gap:∀q:C30RBase H,c30rOriginalF H (adm.product (0,q)).val<1)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×C))(mark:C≃ₜD)(J:Ω×D→M)(act:StationaryFlow C)
 (κ T η lo:ℝ)(kp:0<κ)(tp:0<T)(ep:0<η)
 (ac:Continuous (fun p:ℝ×C=>act.eval p.1 p.2))(per:∀y,act.eval T y=y)
 (action:∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀w,
  J ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),mark (act.eval s w))=H.flow.eval s (J (p,mark w)))
 (event:∀s>lo,∀y,(adm.product (0,e.symm (s,y))).val=J ((Real.exp (-s),Real.exp (-s)),mark y))
 (A:∀i:D,OriginalCountedPhysicalRindlerPatch H J κ i)(W:∀i,OriginalCountedSignedSharpRindlerRoom Qe adm (A i))
 (B:ℝ)(bp:0≤B):
 c30rTod6TheSameOriginalPositiveEndSuppliesItsParametricAngularProofBook.{uT,_,_,_} Qe adm e act
 (fun j=>mark.toOpenPartialHomeomorph.trans (A (mark j.2)).θ) (fun j=>(A (mark j.2)).X) κ 1 1 B 1 lo:=by
 classical
 refine assembleEnd Qe adm e act (fun j=>mark.toOpenPartialHomeomorph.trans (A (mark j.2)).θ) (fun j=>(A (mark j.2)).X) κ 1 1 B 1 lo ?_ ?_
 · intro j
   exact ⟨Set.mem_univ _,(A (mark j.2)).use (A (mark j.2)).center⟩
 · intro j
   exact c30rTod6_each_genuine_marked_mixed_clock_itself_delivers_the_closed_parameter_fixed_positive_sphere_lapse_to_the_actual_native_roots_on_its_unchanged_original_page adm Qe qa qb qψ gap e mark J act κ T η lo kp tp ep ac per action event (mark j.2) (A (mark j.2)) (W (mark j.2)) (A (mark j.2)).center B j.1.val bp j.1.property
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_fixed_comparison_sphere_book_is_chosen_on_the_actual_entire_positive_ordinary_end_in_either_original_time_orientation_before_any_admitted_maximal_roots
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_attained_and_nonattained_mixed_ends_both_have_one_closed_parameter_compact_sphere_book_of_base_lapses_with_their_original_mark_and_no_fictitious_corner
