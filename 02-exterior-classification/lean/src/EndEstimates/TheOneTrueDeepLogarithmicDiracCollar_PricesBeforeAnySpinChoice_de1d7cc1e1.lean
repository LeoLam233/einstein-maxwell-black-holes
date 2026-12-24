import C30RTod6TheSameUncutHorizontalEndPaysItsWholeMeasuredGaussianCylinderDirectlyFromItsActualAllOrderRoof
import C30RSeatSpin.OriginalPhysicalTheSameOriginalClosedLogRosterSuppliesItsOwnTopologicalCollarBeforeTheTrueFiniteRecutR2
import C30RSeatSpin.OriginalPhysicalTheSameDeepLogarithmicCollarKeepsItsActualFiveDiracPricesAndItsNativeSmoothDepthR2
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
open SpinEnd SpinObstruction
local instance c30rTod6DeepDiracCollarActualOrbitChart
 {H':ClassificationInput (M:=M) (S:=S)} : ChartedSpace W (C30RBase H'):=H'.actualOrbitChartedSpace

set_option maxRecDepth 8192 in
/-- The original collar is selected before any spin lift. Its physical
logarithmic height is smooth in the actual Gauss atlas; every spin lift
reads the same bounded slabs, gradient, paired currents and curvature. -/
theorem c30rTod6_the_actual_charged_cylinder_of_the_same_uncut_section_keeps_its_original_smooth_log_clock_and_its_five_Dirac_prices_for_every_spin_lift
 [MeasurableSpace Q][BorelSpace Q][SecondCountableTopology Q][Nonempty Q]
 (N adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)(J₀:ℝ→↥c.val→M)
 (ch:ChartedSpace Y ↥c.val)(e:OpenPartialHomeomorph Q (ℝ×↥c.val))
 (a l₀:ℝ)(w:Q→ℝ)(sw:ContMDiff CutModel RModel ∞ w)(σ:Q→H.actualOutsideOpen)
 (ss:ContMDiff CutModel STModel ∞ σ)(sectionRead:∀q,σ q=N.product (w q,q))
 (time:M→ℝ)(clock:∀p:H.actualOutsideOpen,N.product.symm p=(time p.val,H.actualOrbitProjection p))
 (clockS:ContMDiffOn STModel RModel ∞ time H.outside)
 (kept:C30RTod6TheSameUncutMeasuredRoofCarriesTheFullChargedGaussianOfItsOwnOriginalCountedEnd H N adm Qe R P c D J₀ ch e a l₀ w)
 {I:Type*}(C:ActualGraphNativeLogClockCollars Q I)(i:I)(room:(C.room i:Set Q)=e.source)
 (dep:C.depth i=fun q=>(e q).1):
 letI:=ch
 e.target=Ioi a×ˢ(univ:Set ↥c.val)→
 ContMDiffOn CutModel KM ∞ e e.source→ContMDiffOn KM CutModel ∞ e.symm e.target→
 ∃T:ActualTopologicalProductCollar Q ↥c.val,
    (∀q:Q,q∈T.U↔q∈C.room i ∧ T.lower<C.depth i q) ∧
    (∀q∈T.U,actualSpinRawOriginalCollarClock T q=C.depth i q) ∧
    ∀(phase:ℝ)(C₀:ActualSpatialMetricAtlas Q)(S₀:RestActualNativeSection C₀ H.outside)
       (E₀ Z₀:RestActualSpatialDivergenceField C₀),
 let g := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
 let pair := knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H N σ phase
 let B : MetricField M := fun x=>(pair x).2
 let Ω : MetricField M := fun x=>(pair x).1
 let sh : (x:M)→TVec x→L[ℝ]ℝ := fun x=>g x (N.a⁻¹ • H.T x)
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
    (letI:ChartedSpace W Q:=C₀.actualSamePhysicalChartedSpace
     ContMDiffOn CutModel RModel ∞ (actualSpinRawOriginalCollarClock T) T.U) ∧
    ∀F:ActualC30RMarkedSpinLift C₀,C30RTod2ActualFiveDiracSlabPrices C₀ F E₀ Z₀ T.U (actualSpinRawOriginalCollarClock T):=by
  classical
  letI:=ch
  intro target ef ei
  obtain ⟨b,k,l,kt,ltg,lk,kf,ki,src,rd,lf,li,pay⟩:=
    c30rTod6_the_same_unchanged_horizontal_section_and_its_original_extreme_Gaussian_pay_the_whole_actual_cylinder_without_extra_height_or_curvature_prices
      N adm Qe R P c D J₀ ch e a l₀ w sw σ ss sectionRead time clock clockS kept target ef ei
  let cut:=max (max b a) (C.start i)+1
  have earlier:b<cut:=lt_of_le_of_lt ((le_max_left b a).trans (le_max_left _ _)) (lt_add_one _)
  have orig:a<cut:=lt_of_le_of_lt ((le_max_right b a).trans (le_max_left _ _)) (lt_add_one _)
  have later:C.start i≤cut:=(le_max_right _ _).trans (lt_add_one _).le
  obtain ⟨T,low,source,angle⟩:=c30rTod2_the_same_original_closed_log_roster_itself_pays_the_topological_collar_before_its_final_regular_recut C i e cut later room dep
     (fun s h y=>by rw [target]; exact ⟨orig.trans h,mem_univ y⟩)
  have fits:{q:Q|q∈T.U}⊆l.source:=by
    intro q hq
    have qq: q∈e.source ∧ cut<(e q).1 := (source q).mp hq
    rw [lk,src]
    exact ⟨qq.1,earlier.trans qq.2,mem_univ _⟩
  have raw(q:Q)(hq:q∈T.U):actualSpinRawOriginalCollarClock T q=(e q).1:=
    (actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate T q hq).trans (angle ⟨q,hq⟩).2
  have same:EqOn (actualSpinRawOriginalCollarClock T) (fun q=>(l q).1) T.U:=
    fun q hq=>(raw q hq).trans (rd q (fits hq)).symm
  refine ⟨T,?_,?_,?_⟩
  · intro q
    change q∈T.U ↔ q∈(C.room i:Set Q) ∧ T.lower<C.depth i q
    rw [low,room,dep]
    exact source q
  · intro q hq;rw [dep];exact raw q hq
  · intro phase C₀ S₀ E₀ Z₀ g pair B Ω sh lift met sym pos er zr cf ci
    constructor
    · apply c30rTod2_the_same_native_log_clock_is_smooth_in_the_actual_marked_physical_gauss_chart C₀ ci T.U T.U.isOpen _ _ same
      exact contMDiff_fst.comp_contMDiffOn (lf.mono fits)
    · intro F
      obtain ⟨V,Dmax,Emax,Zmax,Rmax,Tmax,Vn,_,vol,fields⟩:=
        pay phase C₀ S₀ F E₀ Z₀ lift met sym pos er zr cf ci
      exact c30rTod2_the_same_true_five_dirac_prices_restrict_to_any_smaller_open_logarithmic_room
        C₀ F E₀ Z₀ T.U l.source T.U.isOpen fits _ _ same ⟨Tmax,V,Dmax,Emax,Zmax,Rmax,Vn,vol,fields⟩
end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod6_the_actual_charged_cylinder_of_the_same_uncut_section_keeps_its_original_smooth_log_clock_and_its_five_Dirac_prices_for_every_spin_lift
