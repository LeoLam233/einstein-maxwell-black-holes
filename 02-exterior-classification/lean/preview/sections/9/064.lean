import C30RSeatEndsOneMeasuredAngularRoomOfTheActualChargedHorizonSuppliesItsOwnTwoDensityCurrentsAndBothStrictPhysicalSquaresFromOnlyTheTrueScalarDensityEquationR4
import C30RSeatEndsTheExactPhysicalScreenAreaAndItsUniqueChargedCurrentRemoveEveryGlobalFluxCompatibilityInputFromCompactAngularStokesR5
open Set Filter Function Matrix MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]

/-- The equation imposed on the density is the scalar elliptic equation on the
actual measured two-surface, using precisely the original g and material h. -/
def ActualOriginalScreenSolenoidalDensity {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)(Γ:C→ℝ):Prop:=
 ∀i y,y∈Metric.ball (chartAt Y i i) (A i).d→
   (∑k:Fin 2,fderiv ℝ (trueNativeGenuineHorizonAngularMassFlux (A i).A (Γ ∘ (chartAt Y i).symm) k) y (trueChargedAngularBasis k))=0

def ActualOriginalDegenerateHorizonHasZeroChargedShear {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)(Γ:C→ℝ):Prop:=
 ∀i y,y∈Metric.ball (chartAt Y i i) (A i).d→
 let s:=actualOriginalEightFieldStokesData (A i).A ((Γ ∘ (chartAt Y i).symm) ∘ chargedGaussianAngleProjection)
 (∀k l,s.shear k l (chargedGaussianAngleInjection y)=0) ∧ ∀k,s.magnetic (chargedGaussianAngleInjection y) k=0

theorem one_actual_compact_degenerate_horizon_with_any_own_smooth_positive_solenoidal_density_has_zero_weighted_shear_and_zero_genuine_Maxwell_defect_in_every_actual_room
 [IsManifold PC ∞ C][T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ):
 ActualOriginalDegenerateHorizonHasZeroChargedShear A Γ:=by
 let c:=fun i:C=>chartAt Y i
 let O:=fun i:C=>Metric.ball (c i i) (A i).d
 let g:=fun i:C=>Γ ∘ (c i).symm
 let JJ:=fun i:C=>actualPhysicalAngularDensityCurrent (A i).A (g i)
 have sub(i:C){y:Y}(hy:y∈O i):y∈(c i).target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall hy))
 have reg(i:C):ContDiffOn ℝ ∞ (g i) (O i):=by
   intro y hy
   have sm:ContMDiffAt PC PC ∞ (c i).symm y:=(contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=i)).contMDiffAt ((c i).open_target.mem_nhds (sub i hy))
   exact (contMDiffAt_iff_contDiffAt.mp ((gs _).comp y sm)).contDiffWithinAt
 have paid(i:C):=one_true_counted_degenerate_horizon_room_pays_its_local_regular_flux_its_identification_with_the_actual_vector_and_the_exact_zero_shear_and_Maxwell_equality_case
     (A i) (owns i).1 (owns i).2 (g i) (reg i) (fun y _=>gp _) (pde i)
 have van:=the_actual_written_components_of_the_original_charged_current_cannot_have_positive_divergence_anywhere_on_its_real_compact_section
     A Γ gs JJ (fun i=>(paid i).1) (fun i=>(paid i).2.1) (fun i y hy=>((paid i).2.2 y hy).1)
 intro i y hy
 exact (((paid i).2.2 y hy).2).mp (van i y hy)

/-- The above applies to the genuine normalized exponential already counted by
the original reference, and retains the eight actual Einstein--Maxwell fields.
There is no Stokes, chart-gluing, normal extension or curvature hypothesis. -/
theorem the_actual_counted_zero_gravity_reference_owns_one_native_electromagnetic_atlas_in_which_every_positive_density_solving_its_genuine_angular_equation_kills_both_physical_squares
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Y ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∃A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,
   (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A) ∧
   ∀Γ:↥c.val→ℝ,ContMDiff PC RModel ∞ Γ→(∀x,0<Γ x)→ActualOriginalScreenSolenoidalDensity A Γ→ActualOriginalDegenerateHorizonHasZeroChargedShear A Γ:=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q j
 obtain ⟨A,reads⟩:=the_counted_degenerate_reference_supplies_one_angular_only_eight_field_atlas_with_its_same_positive_screen_and_both_original_maxwell_observables R c up T tp D ch u V N model
 obtain ⟨x,hx⟩:=c.property
 have cx:connectedComponent x=c.val:=hx
 have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
 letI : CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cx ▸ geom.2.1)
 letI : Nonempty ↥c.val:=⟨⟨x,cx ▸ mem_connectedComponent⟩⟩
 letI : T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 letI : T2Space (edgeOf R.sectionSet):=inferInstanceAs (T2Space (edgeOf R.sectionSet))
 letI : T2Space ↥c.val:=inferInstanceAs (T2Space ↥c.val)
 letI : SecondCountableTopology ↥c.val:=ChartedSpace.secondCountable_of_sigmaCompact Y (M:=↥c.val)
 letI : MeasurableSpace ↥c.val:=borel _
 letI : BorelSpace ↥c.val:=⟨rfl⟩
 exact ⟨A,reads,fun Γ gs gp pde=>one_actual_compact_degenerate_horizon_with_any_own_smooth_positive_solenoidal_density_has_zero_weighted_shear_and_zero_genuine_Maxwell_defect_in_every_actual_room A reads Γ gs gp pde⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_actual_compact_degenerate_horizon_with_any_own_smooth_positive_solenoidal_density_has_zero_weighted_shear_and_zero_genuine_Maxwell_defect_in_every_actual_room
#print axioms EMClassification.C30RSeatEnds.the_actual_counted_zero_gravity_reference_owns_one_native_electromagnetic_atlas_in_which_every_positive_density_solving_its_genuine_angular_equation_kills_both_physical_squares
