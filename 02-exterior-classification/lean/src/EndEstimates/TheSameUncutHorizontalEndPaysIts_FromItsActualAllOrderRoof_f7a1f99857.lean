import C30RTod6TheSameUncutDegenerateRoofAndAllItsSpatialJetsCarryTheirOwnOriginalChargedHorizonAndActualZeroMark
import C30RTod6TheSameGenuineExtremeGaussianClockBuildsItsActualRechartedEndAndPaysTheBufferedHeightPricesOfTheUncutPhysicalSection
import C30RSeatSpin.OriginalPhysicalTheWholeCountedExtremeDiracEndFollowsFromItsActualFinalGraphWithOnlyTheSameBufferedTwoHeightJetsR2
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge ChartCovariance RestHarmonic
open Recovery StationaryRicci StationaryTransform StationaryPrimitive StationaryRotation KNConverse SpinClifford
open C30RSeatEnds EMClassification.Tod3.SpinObstruction.C30RSeatSpin MeasureTheory
open scoped Topology Manifold ContDiff Matrix BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "W" => SpaceModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "KM" => RModel.prod PC
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 [TopologicalSpace S][ChartedSpace W S][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
local instance c30rTod6WholeTerminalCylinderOriginalPhysicalOrbitNativeChart
 {H':ClassificationInput (M:=M) (S:=S)} : ChartedSpace W (C30RBase H'):=H'.actualOrbitChartedSpace

set_option maxRecDepth 8192 in
/-- The marked original end, not a separately postulated Dirac end, has
one actual logarithmic coordinate and bounded volume, gradient, both
weighted physical fields and native scalar curvature on the very
section whose uncut maximal graphs converged. -/
theorem c30rTod6_the_same_unchanged_horizontal_section_and_its_original_extreme_Gaussian_pay_the_whole_actual_cylinder_without_extra_height_or_curvature_prices
 [MeasurableSpace Q][BorelSpace Q][SecondCountableTopology Q][Nonempty Q]
 (N adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)(J₀:ℝ→↥c.val→M)
 (ch:ChartedSpace Y ↥c.val)(e:OpenPartialHomeomorph Q (ℝ×↥c.val))
 (a l₀:ℝ)(w:Q→ℝ)(sw:ContMDiff CutModel RModel ∞ w)(σ:Q→H.actualOutsideOpen)
 (ss:ContMDiff CutModel STModel ∞ σ)(sectionRead:∀q,σ q=N.product (w q,q))
 (time:M→ℝ)(clock:∀p:H.actualOutsideOpen,N.product.symm p=(time p.val,H.actualOrbitProjection p))
 (clockS:ContMDiffOn STModel RModel ∞ time H.outside)
 (kept:C30RTod6TheSameUncutMeasuredRoofCarriesTheFullChargedGaussianOfItsOwnOriginalCountedEnd H N adm Qe R P c D J₀ ch e a l₀ w):
 letI:=ch
 e.target=Ioi a×ˢ(univ:Set ↥c.val)→
 ContMDiffOn CutModel KM ∞ e e.source→ContMDiffOn KM CutModel ∞ e.symm e.target→
 ∃b:ℝ,∃k l:OpenPartialHomeomorph Q (ℝ×↥c.val),k.target=Ioi b×ˢ(univ:Set ↥c.val) ∧
 l.target=Ioi b×ˢ(univ:Set ↥c.val) ∧ l.source=k.source ∧ (k:Q→ℝ×↥c.val)=(e:Q→ℝ×↥c.val) ∧
 (k.symm:ℝ×↥c.val→Q)=(e.symm:ℝ×↥c.val→Q) ∧ k.source=e.source∩e ⁻¹' (Ioi b×ˢ(univ:Set ↥c.val)) ∧
 (∀q∈l.source,(l q).1=(e q).1) ∧ ContMDiffOn CutModel KM ∞ l l.source ∧ ContMDiffOn KM CutModel ∞ l.symm l.target ∧
 ∀(phase:ℝ)(C₀:ActualSpatialMetricAtlas Q)(S₀:RestActualNativeSection C₀ H.outside)
 (F:ActualC30RMarkedSpinLift C₀)(E₀ Z₀:RestActualSpatialDivergenceField C₀),
 let g := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
 let pair := knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H N σ phase
 let B : MetricField M := fun x=>(pair x).2
 let Ω : MetricField M := fun x=>(pair x).1
 let sh : (x:M)→TVec x→L[ℝ]ℝ := fun x=>g x (N.a⁻¹ • H.T x)
 let d := fun q=>(l q).1
 S₀.lift=(fun q=>(σ q).val) →
 (∀p y,C₀.metric p y=knActualOriginalSectionIntrinsicMetric C₀ (fun q=>(σ q).val) g p y) →
 (∀p y,y∈(C₀.chart p).target→(C₀.metric p y).transpose=C₀.metric p y) →
 (∀p y,y∈(C₀.chart p).target→∀w:Tangent,w≠0→0<spinPhysicalQuadratic (C₀.metric p y) w) →
 (∀p y i,E₀.vector p y i=
   restMassActualNativeSectionPointSign H N.orientation (S₀.lift ∘ (C₀.chart p).symm) y*
   restActualSpatialCyclicDensity (S₀.nativeForm B p y) i/actualHorizontalChartDensity (C₀.metric p) y) →
 Z₀.vector=knActualPhysicalRaisedSectionCurvatureOnShift S₀ Ω sh →
 (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C₀.chart p) (C₀.chart p).source) →
 (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C₀.chart p).symm (C₀.chart p).target) →
 ∃ (V Gmax Emax Zmax Smax Rmax : ℝ),0≤V ∧ b<Rmax ∧
   (∀s≥Rmax,C₀.volume {q | q∈l.source ∧ d q∈Icc s (s+1)}≤ENNReal.ofReal V) ∧
   ∀q∈l.source,Rmax≤d q→
     let w := F.nativeScalarGradient q (d ∘ (C₀.chart q).symm) (C₀.chart q q)
     SpinClifford.dot w w≤Gmax ∧ |E₀.pairing d q|≤Emax ∧ |Z₀.pairing d q|≤Zmax ∧
       |actualNativeFullScalarCurvature (C₀.metric q) (C₀.chart q q)|≤Smax := by
 classical
 letI:=ch
 intro tar ef ei
 obtain ⟨cycles,tr,_lim,l₁,_late,head,geometry,_original,roof⟩:=kept
 obtain ⟨T,u,V,ν,tp,per,model,A,headJ,complete⟩:=geometry
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 let J:=fun (r:ℝ)(y:ℝ×↥c.val)=>(if head.up then H else H.horizonTimeReverse).actualExpBase (V y,r • ν y)
 obtain ⟨owns,gs,gp,pde,_,station,radial,driftRead,ΦS,ini,ic,grp,inv,iso,perΦ,static,comm,_zeroWrite⟩:=complete
 obtain ⟨b₀,high,h,hs,forward,back,rate⟩:=roof
 obtain ⟨b,δ,_,bd,k,l,kt,lt,lk,kf,ki,src,kF,kI,lF,lI,zero,flight,relabel,_hread,prices⟩:=
    c30rTod6_the_same_original_extreme_Gaussian_zero_mark_and_actual_global_roof_pay_both_its_physical_logarithmic_charts_and_all_buffered_Dirac_height_rows
      N Qe e D.P a l₁ head tar ef ei time clock w sw σ sectionRead b₀ high h hs forward back rate
 have sec(q:Q):H.actualOrbitProjection (σ q)=q:=by
   have eq:(w q,q)=(time (N.product (w q,q)).val,H.actualOrbitProjection (N.product (w q,q))):=
     (N.product.symm_apply_apply _).symm.trans (clock _)
   rw [sectionRead]
   exact (congrArg Prod.snd eq).symm
 have keepDepth(q:Q)(qL:q∈l.source):(l q).1=(e q).1:=by
   have pairRead:=relabel q (lk ▸ qL)
   have a₁:=congrArg (fun z:ℝ×↥c.val=>z.1) pairRead
   have pairZero:=congrFun kf q
   have a₂:=congrArg (fun z:ℝ×↥c.val=>z.1) pairZero
   exact a₁.trans a₂
 refine ⟨b,k,l,kt,lt,lk,kf,ki,src,keepDepth,lF,lI,?_⟩
 intro phase C₀ S₀ F E₀ Z₀ g pair B Ω sh d same written sym pos er zr cf ci
 have zeroJ:∀d>b,∀θ:↥c.val,let p:=J (head.Γ θ*Real.exp (-d)) (-Real.exp d,head.Φ (θ,d))
    ∃hp:p∈H.outside,k.symm (d,θ)=H.actualOrbitProjection ⟨p,hp⟩ ∧ time p=0:=by
   change ∀d>b,∀θ:↥c.val,let p:=(fun (r:ℝ)(y:ℝ×↥c.val)=>(if head.up then H else H.horizonTimeReverse).actualExpBase (V y,r • ν y)) (head.Γ θ*Real.exp (-d)) (-Real.exp d,head.Φ (θ,d))
            ∃hp:p∈H.outside,k.symm (d,θ)=H.actualOrbitProjection ⟨p,hp⟩ ∧ time p=0
   rw [←headJ];exact zero
 have liftFlight:=flight
 rw [headJ] at liftFlight
 exact the_original_counted_extreme_end_and_its_same_final_two_alpha_height_jets_supply_its_whole_measured_Dirac_end_and_no_separate_curvature_budget
   N R (P:=P) c head.up ⟨T,tp,per⟩ T tp D ch u V ν model cycles A owns head.Γ gs gp pde radial head.W head.Φ
   driftRead ΦS ini ic grp inv iso perΦ station comm static σ phase C₀ S₀ F E₀ Z₀ k l b δ bd kt lt lk
   time clock clockS zeroJ liftFlight relabel kF kI lF lI sec ss same written sym pos er zr cf ci
   (fun i K low high kc inside=>prices i K low high kc (fun _ z=>(inside z).1))

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod6_the_same_unchanged_horizontal_section_and_its_original_extreme_Gaussian_pay_the_whole_actual_cylinder_without_extra_height_or_curvature_prices
