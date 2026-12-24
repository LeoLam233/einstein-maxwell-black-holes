import C30RSeatEndsTheNormalizedDensityOfTheActualChargedHorizonGivesTheGenuineRadialChangeAndItsOriginalMetricOnAllPhysicalSpacetimeTangentColumnsR4
import C30RSeatEndsTheActualCountedDegenerateEinsteinMaxwellScreenHasStrictlyNegativeGaussianBalanceAndItsOwnPositiveDensityNormalizesItToMinusOneR2
import C30RSeatSpin.OriginalPhysicalEveryTrueAngularComponentOfTheSameBareR20CountedEndRosterIsActuallySimplyConnectedR2
open Set Filter Function Matrix MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "P" => actualNHSpacetimePhase Y
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]

def OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)(Γ:C→ℝ):Prop:=
 ∀i (p:P),p.2.2∈Metric.ball (chartAt Y i i) (A i).d→∀u v:P,
 let B:=(A i).A;let g:=Γ ∘ (chartAt Y i).symm;let z:=chargedGaussianAngleInjection p.2.2
 let f:=originalChargedNativeGammaRadius g;let d:=fderiv ℝ f p
 chartB B.metric (originalChargedNativePhaseVector (f p)) (originalChargedNativePhaseVector (d u)) (originalChargedNativePhaseVector (d v))=
   actualNHSameOneNormalizedModel (originalChargedAngularGram B z) (g p.2.2) p.2.1 (chargedNativePhysicalDriftVector B g p.2.2) u v

/-- This property is attached to the actual normalized positive exponential
of the assigned reference. Its input is just a genuine positive solution of
the physical scalar equation on that same charged horizon. -/
def ActualRadialNormalizationOnTheOwnedZeroGravityReference
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c):Prop:=
 ∀ (up:Bool)(t:ℝ)(_ :0<t)(ch:ChartedSpace Y ↥c.val)(u:↥c.val→ℝ)
   (V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w)),
 ActualNativeCofinalNormalizedChargedGaussianModel R F c up t ch D.P u V N 0→
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∃A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,
 (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A) ∧
 ∀g:↥c.val→ℝ,ContMDiff PC RModel ∞ g→(∀x,0<g x)→ActualOriginalScreenSolenoidalDensity A g→
 ∃a₀:ℝ,a₀<0 ∧ (∀ i y,y∈Metric.ball (chartAt Y i i) (A i).d→
   actualNativeHorizonWrittenBalance (A i).A (g ∘ (chartAt Y i).symm) y=a₀) ∧
 let Γ:=fun y=>(-a₀)⁻¹*g y
 ContMDiff PC RModel ∞ Γ ∧ (∀x,0<Γ x) ∧ ActualOriginalScreenSolenoidalDensity A Γ ∧
 (∀ i y,y∈Metric.ball (chartAt Y i i) (A i).d→actualNativeHorizonWrittenBalance (A i).A (Γ ∘ (chartAt Y i).symm) y= -1) ∧
 OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ

theorem the_same_counted_zero_gravity_exponential_and_its_own_true_mod_two_angular_fillings_pay_the_actual_density_radius_metric_on_all_spacetime_columns
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (fill: EMClassification.Tod3.SpinObstruction.C30RSeatSpin.ActualR20NativeEndAngularSimplyConnected R)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c):
 ActualRadialNormalizationOnTheOwnedZeroGravityReference R F c D:=by
 classical
 intro up t tp ch u V N model
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q j
 obtain ⟨A,owns⟩:=the_counted_degenerate_reference_supplies_one_angular_only_eight_field_atlas_with_its_same_positive_screen_and_both_original_maxwell_observables R c up t tp D ch u V N model
 obtain ⟨x,hx⟩:=c.property
 have cx:connectedComponent x=c.val:=hx
 have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cx ▸ geom.2.1)
 letI:Nonempty ↥c.val:=⟨⟨x,cx ▸ mem_connectedComponent⟩⟩
 letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 letI:T2Space (edgeOf R.sectionSet):=inferInstanceAs (T2Space (edgeOf R.sectionSet))
 letI:T2Space ↥c.val:=inferInstanceAs (T2Space ↥c.val)
 letI:SimplyConnectedSpace ↥c.val:=fill c
 letI:SecondCountableTopology ↥c.val:=ChartedSpace.secondCountable_of_sigmaCompact Y (M:=↥c.val)
 letI:MeasurableSpace ↥c.val:=borel _
 letI:BorelSpace ↥c.val:=⟨rfl⟩
 refine ⟨A,owns,?_⟩
 intro g gs gp pde
 obtain ⟨a,neg,bal,kp,rs,rp,rpde,norm⟩:=the_actual_compact_simply_connected_counted_Einstein_Maxwell_screen_forces_strictly_negative_balance_and_normalizes_its_genuine_positive_solenoidal_density_and_its_own_physical_drift A owns g gs gp pde
 let Γ:=fun y=>(-a)⁻¹*g y
 refine ⟨a,neg,bal,rs,rp,rpde,fun i y h=>(norm i y h).1,?_⟩
 intro i p hy v w
 let e:=chartAt Y i
 let q:=p.2.2
 have qt:q∈e.target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall hy))
 have reg:ContDiffAt ℝ ∞ (Γ ∘ e.symm) q:=contMDiffAt_iff_contDiffAt.mp ((rs _).comp q ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds qt)))
 have coords:actualSingleNullCollarRead (chargedGaussianAngleInjection q)=(0,0,q):=by ext <;>simp [chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
 have inside:chargedGaussianAngleInjection q∈originalChargedGaussianWrittenRoom (A i).δ (A i).O:=by
   change actualSingleNullCollarRead _∈Ioo (-(A i).δ) (A i).δ×ˢ((univ:Set ℝ)×ˢ(A i).O)
   rw [coords]
   have pos:0<(A i).δ:=(A i).positive.1.trans_le (A i).width
   exact ⟨⟨neg_lt_zero.mpr pos,pos⟩,mem_univ _,(A i).ball (Metric.ball_subset_closedBall hy)⟩
 exact the_actual_normalized_charged_Gaussian_metric_in_its_own_density_radius_is_the_native_one_drift_model_on_every_pair_of_spacetime_tangent_vectors (A i).A (owns i).2 (Γ ∘ e.symm) p inside (reg.differentiableAt (by simp)) (rp _) (norm i q hy).1 v w
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_counted_zero_gravity_exponential_and_its_own_true_mod_two_angular_fillings_pay_the_actual_density_radius_metric_on_all_spacetime_columns
