import C30RSeatEndsTheGenuineStationaryAndMaterialMotionsOfEachCountedNormalizedZeroGravityWriterCommuteAndGiveItsOwnPhysicalAxialVelocitiesInTheSameFourMetricR3
import C30RSeatEndsInTheActualAngularRestCaseAllThreeOriginalADMPotentialTracesAreConstantOnTheirEntireConnectedPhysicalHorizonAndThusInvariantUnderEveryGenuineCorotatingAngularFlowR2
import C30RSeatEndsOnTheSameOrdinaryPhysicalEndTheOriginalElectricMagneticAndErnstTwistTracesAreConstantAlongTheTrueGaussianGeneratorsAndStationaryUnderTheirOwnAngularActionR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Matrix Manifold
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RC" => (ModelWithCorners.prod RModel PC)
local notation "RRC" => (ModelWithCorners.prod RModel RC)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]


theorem the_actual_counted_zero_gravity_reference_has_one_smooth_original_ADM_potential_triple_whose_true_screen_trace_is_invariant_under_both_of_its_genuine_angular_motions
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (up:Bool)(T:ℝ)(ch:ChartedSpace Y ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(q:ℝ×↥c.val)→TVec (V q))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0)
 (period:∃s>0,∀x∈c.val,F s x=x)
 (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z):
 letI:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
  let QH:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(w:ℝ×↥c.val)=>QH.actualExpBase (V w,r • N w)
 ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:↥c.val→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (invariant:∀s x,Γ (D.P.eval s x)=Γ x)
 (W:(x:↥c.val)→TangentSpace PC x)(Φ:↥c.val×ℝ→↥c.val)
 (read:∀i y:↥c.val,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))
 (sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)(init:∀x,Φ (x,0)=x)
 (curve:∀x,IsMIntegralCurve (fun s:ℝ=>Φ (x,s)) W)(grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t)),
 ∃p>0,∃δ>0,∃g:ℝ×(ℝ×↥c.val)→V₃,ContMDiff RRC 𝓘(ℝ,V₃) ∞ g ∧
  (∀r∈Ioo (0:ℝ) δ,∀v y,g (r,v,y)=(adm.electric (j r (v,y)),adm.magnetic (j r (v,y)),adm.twist (j r (v,y)))) ∧
  (∀r v y,g (r,v+p,y)=g (r,v,y)) ∧ ActualOriginalTripleOfHorizonTracePrices g ∧
  (∀v y,g (0,v,y)=g (0,0,y)) ∧ (∀s y,g (0,0,D.P.eval s y)=g (0,0,y)) ∧
   ∀s y,g (0,0,Φ (y,s))=g (0,0,y):=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 dsimp only
 intro A owns Γ gs gp pde invariant W Φ wread sm init curve grp
 obtain ⟨p,pp,δ,dp,g,smooth,ag,periodic,prices,gen,stat⟩:=
  the_same_three_literal_ADM_potentials_on_one_original_counted_gaussian_end_have_uniform_all_order_prices_and_a_true_stationary_angular_trace_on_their_original_complete_zero_sheet adm R F c D up T 0 ch u V N model period
 refine ⟨p,pp,δ,dp,g,smooth,ag,periodic,prices,gen,stat,?_⟩
 by_cases fix:∀t y,D.P.eval t y=y
 · intro s y
   exact on_a_nonrotating_original_horizon_the_three_signed_true_ADM_potentials_have_one_actual_constant_trace_on_its_entire_original_angular_body adm R F c D up T 0 ch u V N model fix δ dp g smooth ag (Φ (y,s)) y
 · have circ:=the_true_counted_stationary_action_commutes_with_the_actual_material_flow_of_its_own_stationary_normalized_density_and_generates_at_most_one_effective_axial_circle R c D up T ch u V N model period cycles A owns Γ gs gp pde invariant W Φ wread sm init curve grp
   rcases circ.2.2 with all|⟨Ω,k,Z,_,_,zero,_,_,_,both,_⟩
   · exact False.elim (fix (fun t y=>(all t y).1))
   · have ne:Ω≠0:=by
       intro h;apply fix;intro t y
       exact (both t y).1.trans (by rw [h,zero_mul];exact zero y)
     intro t y
     let s:=k*t/Ω
     have eq:Ω*s=k*t:=by dsimp only [s];field_simp [ne]
     have xy:Φ (y,t)=D.P.eval s y:=(both t y).2.trans (by rw [←eq];exact (both s y).1.symm)
     exact (congrArg (fun z:↥c.val=>g (0,0,z)) xy).trans (stat s y)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_counted_zero_gravity_reference_has_one_smooth_original_ADM_potential_triple_whose_true_screen_trace_is_invariant_under_both_of_its_genuine_angular_motions
