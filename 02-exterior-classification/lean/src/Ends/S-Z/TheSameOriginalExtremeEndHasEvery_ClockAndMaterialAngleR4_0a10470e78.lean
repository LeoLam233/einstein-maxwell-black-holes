import C30RSeatEndsTheSameSignedScalarPotentialAndItsInvariantGenuineGaussianSheetTraceGiveUniformPhysicalLinearJetsInEveryActualMovingReceivingChartOfItsNormalizedExtremeEndR4
import C30RSeatEndsTheActualThreeADMPotentialsHaveOneStationarySheetTraceInvariantUnderBothTheTrueStationaryMotionAndItsPhysicalCorotatingChargedDriftOnTheVerySameZeroGravityEnd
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


theorem the_actual_electric_magnetic_and_Ernst_potentials_of_the_same_normalized_extreme_end_converge_with_every_jet_on_the_true_corotating_scaled_annulus_to_their_own_invariant_angular_traces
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
 (curve:∀x,IsMIntegralCurve (fun s:ℝ=>Φ (x,s)) W)(grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t)) (Γinv:∀s y,Γ (Φ (y,s))=Γ y)(per:∃a>0,∀x,Φ (x,a)=x),
 ∃p>0,∃δ>0,∃g:ℝ×(ℝ×↥c.val)→V₃,ContMDiff RRC 𝓘(ℝ,V₃) ∞ g ∧
  (∀r∈Ioo (0:ℝ) δ,∀v y,g (r,v,y)=(adm.electric (j r (v,y)),adm.magnetic (j r (v,y)),adm.twist (j r (v,y)))) ∧
  (∀r v y,g (r,v+p,y)=g (r,v,y)) ∧ (∀v y,g (0,v,y)=g (0,0,y)) ∧
  (∀s y,g (0,0,D.P.eval s y)=g (0,0,y)) ∧ (∀s y,g (0,0,Φ (y,s))=g (0,0,y)) ∧
  ∀(i:↥c.val)(K:Set E),IsCompact K→(∀z∈K,0<axisRead 1 z ∧ chargedGaussianAngleProjection z∈(chartAt Y i).target)→
   ∃η>0,∀(π:V₃→ℝ), (π=Prod.fst ∨ π=(fun q=>q.2.1) ∨ π=(fun q=>q.2.2))→
   ∀I:List Ix4,∃L≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,
    |gncActualOrdinaryWord I (fun w=>let m:=originalChargedScaledCorotatingEvent j i Γ Φ ε w
      π (adm.electric m,adm.magnetic m,adm.twist m)-π (g (0,0,(chartAt Y i).symm (chargedGaussianAngleProjection w)))) z|≤L*ε:=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 dsimp only
 intro A owns Γ gs gp pde inv W Φ read sm init curve grp Γinv per
 obtain ⟨p,pp,δ,dp,g,smooth,actual,periodic,prices,axis,stable,material⟩:=
    the_actual_counted_zero_gravity_reference_has_one_smooth_original_ADM_potential_triple_whose_true_screen_trace_is_invariant_under_both_of_its_genuine_angular_motions
      adm R c D up T ch u V N model period cycles A owns Γ gs gp pde inv W Φ read sm init curve grp
 refine ⟨p,pp,δ,dp,g,smooth,actual,periodic,axis,stable,material,?_⟩
 intro i K hc hk
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(z:ℝ×↥c.val)=>Q.actualExpBase (V z,r • N z)
 let fields:=fun x:M=>(adm.electric x,adm.magnetic x,adm.twist x)
 let Pr:=fun (π:V₃→ℝ)=>π=Prod.fst ∨ π=(fun q=>q.2.1) ∨ π=(fun q=>q.2.2)
 let Cost:=fun (π:V₃→ℝ)(η:ℝ)=>∀I:List Ix4,∃L≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,
     |gncActualOrdinaryWord I (fun w=>π (fields (originalChargedScaledCorotatingEvent j i Γ Φ ε w))-π (g (0,0,(chartAt Y i).symm (chargedGaussianAngleProjection w)))) z|≤L*ε
 have perField(π:V₃→ℝ)(which:Pr π):∃η>0,Cost π η:=by
   have cs:ContDiff ℝ ∞ π:=by
     rcases which with rfl|rfl|rfl
     · exact contDiff_fst
     · exact contDiff_fst.comp contDiff_snd
     · exact contDiff_snd.comp contDiff_snd
   have gs':ContMDiff RRC RModel ∞ (π ∘ g):=(contMDiff_iff_contDiff.mpr cs).comp smooth
   apply the_same_original_spacetime_scalar_converges_in_every_jet_of_its_genuine_corotating_extreme_annulus_to_its_own_stationary_horizon_trace j A Γ gs gp W Φ sm curve grp Γinv per (π ∘ fields) (π ∘ g) gs' δ dp (fun r hr v y=>congrArg π (actual r hr v y)) (fun s y=>congrArg π (material s y)) _ i K hc hk
   intro k
   obtain ⟨d,h1,b,h2,h3,hr⟩:=prices k
   refine ⟨d,h1,b,h2,h3,?_⟩
   apply hr
   rcases which with rfl|rfl|rfl
   · exact Or.inl rfl
   · exact Or.inr (Or.inl rfl)
   · exact Or.inr (Or.inr rfl)
 obtain ⟨a,ap,ae⟩:=perField Prod.fst (Or.inl rfl)
 obtain ⟨b,bp,be⟩:=perField (fun q=>q.2.1) (Or.inr (Or.inl rfl))
 obtain ⟨d,hp,de⟩:=perField (fun q=>q.2.2) (Or.inr (Or.inr rfl))
 let η:=min a (min b d)
 have rest{π:V₃→ℝ}{t:ℝ}(h:Cost π t)(le:η≤t):Cost π η:=by
   intro I;obtain ⟨L,lp,bound⟩:=h I
   exact ⟨L,lp,fun ε he=>bound ε ⟨he.1,he.2.trans_le le⟩⟩
 refine ⟨η,lt_min ap (lt_min bp hp),?_⟩
 rintro π (rfl|rfl|rfl)
 · exact rest (π:=Prod.fst) ae (min_le_left _ _)
 · exact rest (π:=fun q:V₃=>q.2.1) be ((min_le_right _ _).trans (min_le_left _ _))
 · exact rest (π:=fun q:V₃=>q.2.2) de ((min_le_right _ _).trans (min_le_right _ _))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_electric_magnetic_and_Ernst_potentials_of_the_same_normalized_extreme_end_converge_with_every_jet_on_the_true_corotating_scaled_annulus_to_their_own_invariant_angular_traces
