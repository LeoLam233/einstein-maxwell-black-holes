import C30RSeatSpin.OriginalPhysicalTheSameCountedExtremeModelAndItsActualFinalAlphaGraphProduceTheCompleteLocalMeasuredDiracPricesR2
import C30RSeatSpin.OriginalPhysicalTheTrueSmoothFinalSectionAndItsOwnAlphaRecutSupplyTheActualScaledEventGermWithoutIndependentChartOrDerivativeInputsR3
import C30RSeatSpin.OriginalPhysicalABufferedActualCorotatingHeightWithUniformSecondJetsHasVanishingFirstJetsOnItsOwnFinalCutR3
import C30RSeatSpin.OriginalPhysicalTheSameLocalFinalGraphEstimatesSupplyOneMeasuredWholeDegenerateEndOnItsActualSpinAndGaussBookR2

/-! This is the whole measured extreme end in the original final
Gauss book. The same actual co-rotating logarithmic clock supplies
every written graph germ. Only the real final section and its genuine
buffered height and intrinsic curvature prices remain geometric inputs. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge ChartCovariance RestHarmonic
open Recovery StationaryRicci StationaryTransform StationaryPrimitive StationaryRotation KNConverse SpinClifford
open C30RSeatEnds EMClassification.Tod3.SpinObstruction.C30RSeatSpin MeasureTheory
open scoped Topology Manifold ContDiff Matrix BigOperators ENNReal
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "W" => SpaceModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "KM" => RModel.prod PC
local notation "V₃" => (ℝ×(ℝ×ℝ))

variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace W S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

private theorem compact_true_spatial_cut_in_an_open_buffer_has_one_positive_closed_ball_width
    (K U : Set W) (kc : IsCompact K) (uo : IsOpen U) (inside : K⊆U) :
    ∃b>0,∀x∈K,Metric.closedBall x b⊆U := by
  obtain ⟨V,Vu,_,Vsub⟩ := lebesgue_number_of_compact_open kc uo inside
  obtain ⟨ε,ep,sm⟩ := Metric.mem_uniformity_dist.mp Vu
  refine ⟨ε/2,by positivity,?_⟩
  intro x hx y hy
  apply Vsub x hx
  have close : dist y x≤ε/2 := Metric.mem_closedBall.mp hy
  rw [dist_comm] at close
  change (x,y)∈V
  exact sm (close.trans_lt (by linarith))

set_option maxHeartbeats 3000000 in
theorem the_same_counted_original_extreme_end_and_its_actual_final_alpha_height_supply_the_whole_measured_Dirac_end_from_the_genuine_buffered_maximal_graph
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {time:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H time)
 (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (period:∃a>0,∀y∈c.val,P a y=y)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Y ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
 (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(z:ℝ×↥c.val)=>Q.actualExpBase (V z,r • N z)
 ∀A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,
 (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)→
 ∀Γ:↥c.val→ℝ,ContMDiff PC RModel ∞ Γ→(∀x,0<Γ x)→ActualOriginalScreenSolenoidalDensity A Γ→
 OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ→
 ∀(driftField:(x:↥c.val)→TangentSpace PC x)(Φ:↥c.val×ℝ→↥c.val),
 (∀i y:↥c.val,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (driftField y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))→
 ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ→(∀x,Φ (x,0)=x)→
 (∀x,IsMIntegralCurve (fun t=>Φ (x,t)) driftField)→(∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))→
 (∀s y,Γ (Φ (y,s))=Γ y)→
 (∀s x,∀v w:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
  (mfderiv PC PC (fun z=>Φ (z,s)) x v) (mfderiv PC PC (fun z=>Φ (z,s)) x w)=actualOriginalChargedTangentGram A x v w)→
 (∃a>0,∀x,Φ (x,a)=x)→
 (∀s y,Γ (D.P.eval s y)=Γ y)→(∀s t y,D.P.eval s (Φ (y,t))=Φ (D.P.eval s y,t))→
 OriginalActualCorotatingChargedGaussianMetric A Γ Φ→

 let Q₀ := OrbitSpace H.flow H.outside
 letI : ChartedSpace W Q₀ := H.actualOrbitChartedSpace
 ∀ [MeasurableSpace Q₀] [BorelSpace Q₀] [SecondCountableTopology Q₀] [Nonempty Q₀],
 ∀ (σ : Q₀→H.actualOutsideOpen) (phase : ℝ)
 (C₀ : ActualSpatialMetricAtlas Q₀) (S₀ : RestActualNativeSection C₀ H.outside)
 (F : ActualC30RMarkedSpinLift C₀) (E₀ Z₀ : RestActualSpatialDivergenceField C₀)
 (k l : OpenPartialHomeomorph Q₀ (ℝ×↥c.val)) (b δ : ℝ)
 (bd : Real.exp (-b)≤δ) (kt : k.target=Ioi b×ˢ(univ:Set ↥c.val))
 (lt : l.target=Ioi b×ˢ(univ:Set ↥c.val)) (lk : l.source=k.source)
 (t : M→ℝ) (clock : ∀p:H.actualOutsideOpen,adm.product.symm p=(t p.val,H.actualOrbitProjection p))
 (clockS : ContMDiffOn STModel RModel ∞ t H.outside)
 (zero : ∀d>b,∀θ : ↥c.val,
   let p := j (Γ θ*Real.exp (-d)) (-Real.exp d,Φ (θ,d))
   ∃hp:p∈H.outside,k.symm (d,θ)=H.actualOrbitProjection ⟨p,hp⟩ ∧ t p=0),
 let G := fun (r t : ℝ) (y : ↥c.val)=>let a:=Φ (y,-Real.log r); j (Γ a*r) (t-1/r,a)
 let graphTime := fun q=>orientedStationaryTime up (t (σ q).val)
 let a := fun q=>D.P.eval (graphTime q) (k q).2
 let g := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H adm σ
 let pair := knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H adm σ phase
 let B : MetricField M := fun x=>(pair x).2
 let Ω : MetricField M := fun x=>(pair x).1
 let sh : (x:M)→TVec x→L[ℝ]ℝ := fun x=>g x (adm.a⁻¹ • H.T x)
 let d := fun q=>(l q).1
 (∀r∈Ioo (0:ℝ) δ,∀t v θ,G r (t+orientedStationaryTime up v) (D.P.eval (orientedStationaryTime up v) θ)=
      H.flow.eval v (G r t θ)) →
 (∀q∈k.source,l q=((k q).1,Φ (a q,Real.exp (-(k q).1)*graphTime q))) →
 ContMDiffOn CutModel KM ∞ k k.source → ContMDiffOn KM CutModel ∞ k.symm k.target →
 ContMDiffOn CutModel KM ∞ l l.source → ContMDiffOn KM CutModel ∞ l.symm l.target →
 (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
 S₀.lift=(fun q=>(σ q).val) →
 (∀p y,C₀.metric p y=knActualOriginalSectionIntrinsicMetric C₀ (fun q=>(σ q).val) g p y) →
 (∀p y,y∈(C₀.chart p).target→(C₀.metric p y).transpose=C₀.metric p y) →
 (∀p y,y∈(C₀.chart p).target→∀w:Tangent,w≠0→0<spinPhysicalQuadratic (C₀.metric p y) w) →
 (∀p y i,E₀.vector p y i=
   restMassActualNativeSectionPointSign H adm.orientation (S₀.lift ∘ (C₀.chart p).symm) y*
   restActualSpatialCyclicDensity (S₀.nativeForm B p y) i/actualHorizontalChartDensity (C₀.metric p) y) →
 Z₀.vector=knActualPhysicalRaisedSectionCurvatureOnShift S₀ Ω sh →
 (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C₀.chart p) (C₀.chart p).source) →
 (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C₀.chart p).symm (C₀.chart p).target) →
 (∀(i:↥c.val) (K Kplus : Set Y) (e : ℝ→OpenPartialHomeomorph Q₀ W),
   let W₀ := originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK)
   let U₀ := originalCylinderAxisCL ⁻¹' (Ioo (Real.exp (-1)/2) 2×ˢinterior Kplus)
   let v := fun n x=>Real.exp (-n)*graphTime ((e n).symm x)
   let h := fun n=>restMassActualNativeSpatialSectionPull (S₀.lift ∘ (e n).symm) g
   IsCompact K → IsCompact Kplus → K⊆interior Kplus →
   Kplus⊆(chartAt Y i).target∩Metric.ball (chartAt Y i i) (A i).d →
   (∀n>b,(e n).source={q | q∈l.source ∧ (l q).2∈(chartAt Y i).source} ∧
     ContMDiffOn CutModel CutModel ∞ (e n) (e n).source ∧
     ContMDiffOn CutModel CutModel ∞ (e n).symm (e n).target ∧ W₀⊆(e n).target ∧
     (∀y∈(e n).target,(l ((e n).symm y)).1= -Real.log (Real.exp (-n)*y 0)) ∧
     (∀y∈(e n).target,l ((e n).symm y)=(n-Real.log (y 0),(chartAt Y i).symm (originalCylinderAxisCL y).2))) →
   TendstoUniformlyOn v (fun _=>0) atTop U₀ ∧
   (∃B≥0,∀ᶠ n : ℝ in atTop,∀y∈U₀,DifferentiableAt ℝ (v n) y ∧
     DifferentiableAt ℝ (fderiv ℝ (v n)) y ∧ ‖fderiv ℝ (fderiv ℝ (v n)) y‖≤B) ∧
   ∃C≥0,∀ᶠ n : ℝ in atTop,∀x∈W₀,|actualNativeFullScalarCurvature (h n) x|≤C) →
 ∃ (V Gmax Emax Zmax Smax Rmax : ℝ),0≤V ∧ b<Rmax ∧
   (∀s≥Rmax,C₀.volume {q | q∈l.source ∧ d q∈Icc s (s+1)}≤ENNReal.ofReal V) ∧
   ∀q∈l.source,Rmax≤d q→
     let w := F.nativeScalarGradient q (d ∘ (C₀.chart q).symm) (C₀.chart q q)
     SpinClifford.dot w w≤Gmax ∧ |E₀.pairing d q|≤Emax ∧ |Z₀.pairing d q|≤Zmax ∧
       |actualNativeFullScalarCurvature (C₀.metric q) (C₀.chart q q)|≤Smax := by
 classical
 obtain ⟨centerLabel,centerComponent⟩ := c.property
 have angleCompact : IsCompact c.val := by
   rw [←centerComponent]
   exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 centerLabel).2.1
 letI : CompactSpace ↥c.val := isCompact_iff_compactSpace.mp angleCompact
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 letI : ChartedSpace W (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
 letI : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
 intro Q j A owns Γ gs gp pde radial driftField Φ read sm init ic grp inv iso per station comm static Q₀
 intro mA mB mC mN σ phase C₀ S₀ F E₀ Z₀ k l b δ bd kt lt lk t clock clockS zero G graphTime a g pair B Ω sh d
 intro eqv rec kf ki lf li sec ss same written sym pos er zr cf ci truePrices
 let work := fun i:↥c.val=>Metric.ball (chartAt Y i i) (A i).d
 have workO (i : ↥c.val):IsOpen (work i) := Metric.isOpen_ball
 have centre (i : ↥c.val):chartAt Y i i∈work i := Metric.mem_ball_self (A i).positive.2
 refine the_same_prescribed_local_final_section_estimates_collect_into_one_true_whole_end_volume_gradient_and_both_original_Gauss_current_prices
   adm σ phase C₀ S₀ F E₀ Z₀ l b lt work workO centre same written sym pos er zr cf ci lf li ?_
 intro i K Kplus e W₀ s₀ h Kc Kpc buf chart cal
 obtain ⟨vc,bound,C,Cn,curv⟩:=truePrices i K Kplus e Kc Kpc buf chart cal
 let U₀ := originalCylinderAxisCL ⁻¹' (Ioo (Real.exp (-1)/2) 2×ˢinterior Kplus)
 let v := fun n x=>Real.exp (-n)*graphTime ((e n).symm x)
 let s := fun n x=>(σ ((e n).symm x)).val
 let η := fun n x=>a ((e n).symm x)
 have K₀ : IsCompact W₀ := by
   have eq : (originalCylinderAxisCL.symm : ℝ×Y→W) '' (Icc (Real.exp (-1)) 1×ˢK)=W₀ := by
     ext x
     constructor
     · rintro ⟨q,hq,rfl⟩
       change originalCylinderAxisCL (originalCylinderAxisCL.symm q)∈Icc (Real.exp (-1)) 1×ˢK
       rwa [originalCylinderAxisCL.apply_symm_apply]
     · intro hx;exact ⟨originalCylinderAxisCL x,hx,originalCylinderAxisCL.symm_apply_apply x⟩
   rw [←eq]
   exact (isCompact_Icc.prod Kc).image originalCylinderAxisCL.symm.continuous
 have Uo : IsOpen U₀ := (isOpen_Ioo.prod isOpen_interior).preimage originalCylinderAxisCL.continuous
 have iU : W₀⊆U₀ := by
   intro x hx
   have ep : 0<Real.exp (-1) := Real.exp_pos _
   exact ⟨⟨(show Real.exp (-1)/2<Real.exp (-1) by linarith).trans_le hx.1.1,hx.1.2.trans_lt (by norm_num)⟩,buf hx.2⟩
 have cv0 : TendstoUniformlyOn v (fun _=>0) atTop W₀ := fun Ent hEnt=>
   (vc Ent hEnt).mono (fun _ h x hx=>h x (iU hx))
 obtain ⟨w,wp,width⟩:=compact_true_spatial_cut_in_an_open_buffer_has_one_positive_closed_ball_width W₀ U₀ K₀ Uo iU
 obtain ⟨B0,Bp,HB⟩:=bound
 have dv0 := the_true_uniformly_vanishing_scaled_height_with_its_same_buffered_second_jet_bound_has_a_uniformly_vanishing_native_first_jet
   atTop W₀ U₀ w B0 wp Bp width v vc HB
 have evChart : ∀ᶠ n : ℝ in atTop,(e n).source⊆l.source ∧ W₀⊆(e n).target ∧
     ContMDiffOn NativeSpaceModel CutModel ∞ (e n).symm (e n).target ∧
     (∀x∈(e n).target,l ((e n).symm x)=(n-Real.log (x 0),(chartAt Y i).symm (originalCylinderAxisCL x).2) ∧
       (l ((e n).symm x)).1= -Real.log (Real.exp (-n)*x 0)) := by
   filter_upwards [eventually_gt_atTop b] with n hn
   obtain ⟨src,_,sm,target,rad,coord⟩:=cal n hn
   have forward : (e n).source⊆l.source := by intro x hx;rw [src] at hx;exact hx.1
   exact ⟨forward,target,sm,fun x hx=>⟨coord x hx,rad x hx⟩⟩
 have rpos (x : W) (hx:x∈W₀) : 0<x 0 := (Real.exp_pos (-1)).trans_le hx.1.1
 have aIn (x : W) (hx:x∈W₀) : actualEndFixedAlphaDirection x∈(chartAt Y i).target :=
   (chart (interior_subset (buf hx.2))).1
 obtain ⟨vd,ev⟩ :=
   the_actual_smooth_final_section_and_its_literal_alpha_recut_have_their_own_native_scaled_height_derivative_and_physical_event_germ_on_each_late_compact_window
     adm t clock clockS k l b δ bd kt lk up D.P.eval j Γ Φ sm.continuous init grp inv zero
     σ sec i W₀ K₀ e ss kf ki eqv rec evChart rpos aIn cv0
 have equalS : s₀=s := by
   funext n x
   change S₀.lift ((e n).symm x)=(σ ((e n).symm x)).val
   exact congrFun same _
 change ∀ᶠ n : ℝ in atTop,∀x∈W₀,
   |actualNativeFullScalarCurvature (restMassActualNativeSpatialSectionPull (s₀ n) g) x|≤C at curv
 rw [equalS] at curv
 have exactH : h=(fun n=>restMassActualNativeSpatialSectionPull (s₀ n) g) := rfl
 rw [exactH,equalS]
 exact the_same_original_counted_extreme_end_and_the_actual_final_maximal_graph_in_its_true_alpha_room_produce_the_complete_local_measured_Dirac_end_prices
   adm R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial driftField Φ read sm init ic grp inv iso per station comm static σ phase i
   K Kplus Kc Kpc buf (fun _ hy=>(chart hy).2) s η v C Cn sec ss vd cv0 dv0 ev curv

#print axioms the_same_counted_original_extreme_end_and_its_actual_final_alpha_height_supply_the_whole_measured_Dirac_end_from_the_genuine_buffered_maximal_graph

end
end EMClassification.Tod3.C30RSeatFlux
