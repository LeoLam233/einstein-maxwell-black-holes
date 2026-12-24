import C30RTod6ActualOpenSignedPressureChamber

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix TopologicalSpace ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform Tod3.Recovery
open scoped Topology BigOperators Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

def c30rTod6AWholeTrueFinitePositiveRoomHasOriginalNondegenerateRegularMetric
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(X:E→M)(p:E)(U:Set E):Prop:=
 ∀μ ν:ℝ,0<μ→0<ν→let F:=c30rTod6PhysicalNullRelabel μ ν
 ∃V:Opens E,p∈V ∧ MapsTo F V U ∧ ∀s∈Icc (0:ℝ) 1,∀z∈V,0<F z 0→0<F z 1→
 IsUnit ((c30rTod6TrueScaledRegularPull μ ν (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s))) z).det

/-- Probe the physical chamber in the *horizontal test covector* only to
prove nondegeneracy of its ambient metric. No zero radial or angular
slope is imposed on any actual maximal graph. -/
theorem c30rTod6_one_physical_signed_chamber_at_a_finite_axis_pays_nonsingularity_of_the_actual_regular_metric_for_all_parameters_before_any_maximal_graph_is_selected
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(X:E→M)
 (p:E)(p₀:p 0=0)(p₁:p 1=0)(U:Opens E)(pu:p∈U)(h:ℝ→Cov2)
 (ch:c30rTod6OpenPhysicalChamber h p)
 (positive:∀s∈Icc (0:ℝ) 1,∀z∈U,0<z 0→0<z 1→h s z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) z):
 c30rTod6AWholeTrueFinitePositiveRoomHasOriginalNondegenerateRegularMetric Q X p U:=by
 intro μ ν mp np F
 let lo:=min μ ν
 let hi:=max μ ν
 have lr:lo≤hi:=(min_le_left μ ν).trans (le_max_left μ ν)
 have m:μ∈Icc lo hi:=⟨min_le_left _ _,le_max_left _ _⟩
 have n:ν∈Icc lo hi:=⟨min_le_right _ _,le_max_right _ _⟩
 obtain ⟨c,cp,Z,zc,all⟩:=ch lo hi 0 (lt_min mp np) lr (by norm_num) (by norm_num)
 let B:E→E×Ω:=fun z=>(F z,0)
 have bc:Continuous B:=F.continuous.prodMk continuous_const
 let V:Opens E:=⟨F ⁻¹' (U:Set E) ∩ B ⁻¹' (Z:Set (E×Ω)),(U.isOpen.preimage F.continuous).inter (Z.isOpen.preimage bc)⟩
 have fixed:F p=p:=c30rTod6_true_positive_units_fix_angular_zero μ ν p p₀ p₁
 have vp:p∈V:=by
   change F p∈U ∧ (F p,(0:Ω))∈Z;rw [fixed];exact ⟨pu,zc⟩
 refine ⟨V,vp,(fun _ hz=>hz.1),?_⟩
 intro s hs z hz a b
 have test:=all s hs μ m ν n 0 (by norm_num) (F z) 0 hz.2
 let G:=c30rTod6LoadedRegularGram μ ν (h s (F z))
 have good:IsUnit G.det:=by
   by_contra bad
   have zero:G⁻¹=0:=Matrix.nonsing_inv_apply_not_isUnit G bad
   have vanish:c30rTod6MeasuredGraphPrice G 0 0=0:=by
     unfold c30rTod6MeasuredGraphPrice
     rw [zero]
     simp
   change c<c30rTod6MeasuredGraphPrice G 0 0 at test
   rw [vanish] at test
   exact (lt_asymm cp test)
 rw [c30rTod6_true_regular_pull_at_original_point,←positive s hs (F z) hz.1 a b]
 exact good

variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem c30rTod6_the_true_mixed_finite_comparison_family_has_a_shared_nondegenerate_regular_physical_ambient_on_both_of_its_original_positive_axes
 {C:Type*}[TopologicalSpace C](H:ClassificationInput (M:=M) (S:=S))(Y:(ℝ×ℝ)×C→M)
 {τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C)
 (A:OriginalCountedPhysicalRindlerPatch H Y κ i)(W:OriginalCountedSignedSharpRindlerRoom Qe adm A)
 (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,H.flow.eval T (Y (q,y))=Y ((a*q.1,q.2/a),y)):
 c30rTod6AWholeTrueFinitePositiveRoomHasOriginalNondegenerateRegularMetric Qe A.X (c30rTod5LiftArmScreen (A.θ i)) W.O:=by
 let p:=c30rTod5LiftArmScreen (A.θ i)
 obtain ⟨U,pu,sub,rev,ch,field⟩:=c30rTod6_mixed_positive_mark_has_one_open_box_for_the_real_deformation_all_bounded_null_units_and_all_strictly_subnull_meridian_slopes H Y adm Qe κ T a d gt dp i A W ret
 have non:=c30rTod6_one_physical_signed_chamber_at_a_finite_axis_pays_nonsingularity_of_the_actual_regular_metric_for_all_parameters_before_any_maximal_graph_is_selected
   Qe A.X p (by simp [p,c30rTod5LiftArmScreen,eAxis]) (by simp [p,c30rTod5LiftArmScreen,eAxis]) U pu _ ch (fun s hs=>(field s hs).2)
 intro μ ν mp np F
 obtain ⟨V,hv,into,good⟩:=non μ ν mp np
 exact ⟨V,hv,(fun z hz=>sub (into hz)),good⟩

theorem c30rTod6_the_true_ordinary_gaussian_comparison_family_produces_a_nondegenerate_regular_physical_chart_on_its_own_positive_sector_in_either_original_time_orientation
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:=ch
 let K:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>K.actualExpBase (V w,r • N w)
 ∀i:↥c.val,∃A:ActualNativeGaussianFermiWriter H J κ T i,∃W:OriginalCountedSignedSharpOrdinaryRoom Qe adm A,
  c30rTod6AWholeTrueFinitePositiveRoomHasOriginalNondegenerateRegularMetric Qe (actualArmSpacetimeRead J κ i) (c30rTod5LiftArmScreen ((chartAt Ω i) i)) W.O:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold 𝓘(ℝ,Ω) ∞ ↥c.val:=model.2.1
 intro K J i
 obtain ⟨A,W,U,pu,sub,rev,cha,field⟩:=c30rTod6_ordinary_positive_mark_has_one_open_box_for_the_real_deformation_all_bounded_null_units_and_all_strictly_subnull_meridian_slopes adm Qe qa qb qψ R c up T tp D ch u V N κ kp model i
 let p:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 have non:=c30rTod6_one_physical_signed_chamber_at_a_finite_axis_pays_nonsingularity_of_the_actual_regular_metric_for_all_parameters_before_any_maximal_graph_is_selected
   Qe (actualArmSpacetimeRead J κ i) p (by simp [p,c30rTod5LiftArmScreen,eAxis]) (by simp [p,c30rTod5LiftArmScreen,eAxis]) U pu _ cha (fun s hs=>(field s hs).2)
 refine ⟨A,W,?_⟩
 intro μ ν mp np F
 obtain ⟨V',hv,into,good⟩:=non μ ν mp np
 exact ⟨V',hv,(fun z hz=>sub (into hz)),good⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_mixed_finite_comparison_family_has_a_shared_nondegenerate_regular_physical_ambient_on_both_of_its_original_positive_axes
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_ordinary_gaussian_comparison_family_produces_a_nondegenerate_regular_physical_chart_on_its_own_positive_sector_in_either_original_time_orientation
