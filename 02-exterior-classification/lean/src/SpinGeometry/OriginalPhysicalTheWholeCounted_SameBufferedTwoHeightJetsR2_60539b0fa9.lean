import C30RSeatSpin.OriginalPhysicalTheWholeCountedExtremeDiracEndFollowsFromItsActualFinalGraphAndTheSameBufferedOriginalHeightEstimatesR6
import C30RSeatSpin.OriginalPhysicalTheActualCountedExtremeEndPaysItsMeasuredDiracRowsFromItsSameTwoBufferedHeightJetsAndTrueTimelikeCylinderR2

/-! In the genuine co-rotating chart the scaled inverse is fixed by the
original depth and the physical angular label. Work on a larger native
rectangle, not just on the cutoff slab. The larger room gives the real
graph germ and the vanishing first jet. Comparison on the overlap uses
both actual inverse readers and their same original atlas, so the
measured cutoff book receives its true fields and its own scalar. -/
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

private theorem isCompact_actual_alpha_rectangle
  (a b : ℝ) (K : Set Y) (Kc : IsCompact K) :
  IsCompact (originalCylinderAxisCL ⁻¹' (Icc a b×ˢK)) := by
  have e : (originalCylinderAxisCL.symm : ℝ×Y→W) '' (Icc a b×ˢK)=
      originalCylinderAxisCL ⁻¹' (Icc a b×ˢK) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change originalCylinderAxisCL (originalCylinderAxisCL.symm y)∈Icc a b×ˢK
      rwa [originalCylinderAxisCL.apply_symm_apply]
    · intro hx
      exact ⟨originalCylinderAxisCL x,hx,originalCylinderAxisCL.symm_apply_apply x⟩
  rw [←e]
  exact (isCompact_Icc.prod Kc).image originalCylinderAxisCL.symm.continuous

private theorem actual_fixed_alpha_positive_congruence
    (J h : SpinRealMatrix) (hJ : J.det≠0)
    (pos : ∀v : Tangent,v≠0→0<spinPhysicalQuadratic h v) :
    ∀v : Tangent,v≠0→0<spinPhysicalQuadratic (J.transpose*h*J) v := by
  intro v hv
  have nonzero : J.mulVec v≠0 := by
    intro z
    have w := congrArg (fun u=>J⁻¹.mulVec u) z
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJ),
      Matrix.one_mulVec,Matrix.mulVec_zero] at w
    exact hv w
  have form : spinPhysicalQuadratic (J.transpose*h*J) v=spinPhysicalQuadratic h (J.mulVec v) := by
    simp only [spinPhysicalQuadratic,Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,
      dotProduct,Fin.sum_univ_three]
    ring
  rw [form]
  exact pos (J.mulVec v) nonzero

set_option maxHeartbeats 18000000 in
theorem the_original_counted_extreme_end_and_its_same_final_two_alpha_height_jets_supply_its_whole_measured_Dirac_end_and_no_separate_curvature_budget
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
 (∀(i:↥c.val) (K : Set Y) (a₀ a₁ : ℝ),
   IsCompact K → K⊆(chartAt Y i).target∩Metric.ball (chartAt Y i i) (A i).d → 0<a₀ → a₀<a₁ →
   ∀ e : ℝ→OpenPartialHomeomorph Q₀ W,
   (∀ n,(e n).source={q | q∈l.source ∧ (l q).2∈(chartAt Y i).source} ∧
      (e n).target=originalCylinderAxisCL ⁻¹' (Ioo 0 (Real.exp (n-b))×ˢ(chartAt Y i).target) ∧
      ContMDiffOn CutModel CutModel ∞ (e n) (e n).source ∧
      ContMDiffOn CutModel CutModel ∞ (e n).symm (e n).target ∧
      (∀y∈(e n).target,l ((e n).symm y)=(n-Real.log (y 0),(chartAt Y i).symm (originalCylinderAxisCL y).2))) →
   let B := originalCylinderAxisCL ⁻¹' (Icc a₀ a₁×ˢK)
   let v := fun n x=>Real.exp (-n)*graphTime ((e n).symm x)
   TendstoUniformlyOn v (fun _=>0) atTop B ∧
   ∃J≥0,∀ᶠ n in atTop,∀x∈B,DifferentiableAt ℝ (v n) x ∧ DifferentiableAt ℝ (fderiv ℝ (v n)) x ∧
      ‖fderiv ℝ (fderiv ℝ (v n)) x‖≤J ∧
      ∀i,let p:=fun y=>normCutSpatialPartial (v n) y i;
        |p x|≤J ∧ ∀j,|normCutSpatialPartial p x j|≤J) →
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
 intro eqv rec kf ki lf li sec ss same written sym pos er zr cf ci trueHeights
 let work := fun i:↥c.val=>Metric.ball (chartAt Y i i) (A i).d
 have workO (i : ↥c.val):IsOpen (work i) := Metric.isOpen_ball
 have centre (i : ↥c.val):chartAt Y i i∈work i := Metric.mem_ball_self (A i).positive.2
 refine the_same_prescribed_local_final_section_estimates_collect_into_one_true_whole_end_volume_gradient_and_both_original_Gauss_current_prices
   adm σ phase C₀ S₀ F E₀ Z₀ l b lt work workO centre same written sym pos er zr cf ci lf li ?_
 intro i K Kplus e W₀ s₀ h₀ Kc Kpc buf chart cal
 let χ := chartAt Y i
 let U₀ := originalCylinderAxisCL ⁻¹' (Ioo (Real.exp (-1)/2) 2×ˢinterior Kplus)
 let Cbuf := originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)/2) 2×ˢKplus)
 have cb : IsCompact Cbuf := isCompact_actual_alpha_rectangle _ _ _ Kpc
 have inc : U₀⊆Cbuf := fun _ hx=>⟨⟨hx.1.1.le,hx.1.2.le⟩,interior_subset hx.2⟩
 have WU : W₀⊆U₀ := by
   intro x hx
   exact ⟨⟨(show Real.exp (-1)/2<Real.exp (-1) by linarith [Real.exp_pos (-1)]).trans_le hx.1.1,
     hx.1.2.trans_lt (by norm_num)⟩,buf hx.2⟩
 obtain ⟨Kwide,Kwc,Kw,fit⟩ := exists_compact_between Kpc (χ.open_target.inter (workO i)) chart
 let a₀ := Real.exp (-1)/4
 have a₀p : 0<a₀ := by positivity
 have a₀s : a₀<Real.exp (-1)/2 := by dsimp only [a₀];linarith [Real.exp_pos (-1)]
 have a₀t : a₀<4 := by
   have r : Real.exp (-1)<1 := by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num)
   dsimp only [a₀]
   linarith only [r]
 let Bwide := originalCylinderAxisCL ⁻¹' (Icc a₀ 4×ˢKwide)
 let Wwide := originalCylinderAxisCL ⁻¹' (Ioo a₀ 4×ˢinterior Kwide)
 have Wopen : IsOpen Wwide := (isOpen_Ioo.prod isOpen_interior).preimage originalCylinderAxisCL.continuous
 have cW : Cbuf⊆Wwide := fun _ hx=>⟨⟨a₀s.trans_le hx.1.1,hx.1.2.trans_lt (by norm_num)⟩,Kw hx.2⟩
 have WB : Wwide⊆Bwide := fun _ hx=>⟨⟨hx.1.1.le,hx.1.2.le⟩,interior_subset hx.2⟩
 have cB : Cbuf⊆Bwide := cW.trans WB
 choose ee eeS eeT eeF eeI eeW eeR eeU using (fun n : ℝ =>
   the_same_original_normalized_degenerate_log_product_has_a_genuine_scaled_three_dimensional_chart_in_each_of_its_own_angular_rooms
     l χ b n lt lf li (contMDiffOn_chart (I:=PC) (n:=∞) (x:=i)) (contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=i)))
 let s := fun n x=>(σ ((ee n).symm x)).val
 let η := fun n x=>a ((ee n).symm x)
 let v := fun n x=>Real.exp (-n)*graphTime ((ee n).symm x)
 have Tarr : ∀ᶠ n : ℝ in atTop,Bwide⊆(ee n).target := by
   filter_upwards [eventually_gt_atTop (b+Real.log 4)] with n hn x hx
   rw [eeT n]
   have grow : (4:ℝ)<Real.exp (n-b) := by
     have q : Real.log 4<n-b := by linarith only [hn]
     have h := Real.exp_lt_exp.mpr q
     rwa [Real.exp_log (by norm_num : (0:ℝ)<4)] at h
   exact ⟨⟨a₀p.trans_le hx.1.1,hx.1.2.trans_lt grow⟩,(fit hx.2).1⟩
 obtain ⟨v0,L,Ln,price⟩ :=
   trueHeights i Kwide a₀ 4 Kwc fit a₀p a₀t ee
     (fun n=>⟨eeS n,eeT n,eeF n,eeI n,fun x hx=>(eeR n x hx).1⟩)
 obtain ⟨w,wp,width⟩ :=
   compact_true_spatial_cut_in_an_open_buffer_has_one_positive_closed_ball_width Cbuf Wwide cb Wopen cW
 have dv0 : TendstoUniformlyOn (fun n=>fderiv ℝ (v n)) (fun _=>0) atTop Cbuf :=
   the_true_uniformly_vanishing_scaled_height_with_its_same_buffered_second_jet_bound_has_a_uniformly_vanishing_native_first_jet
     atTop Cbuf Wwide w L wp Ln width v (v0.mono WB)
     (price.mono (fun _ h x hx=>⟨(h x (WB hx)).1,(h x (WB hx)).2.1,(h x (WB hx)).2.2.1⟩))
 have evChart : ∀ᶠ n : ℝ in atTop,(ee n).source⊆l.source ∧ Cbuf⊆(ee n).target ∧
     ContMDiffOn NativeSpaceModel CutModel ∞ (ee n).symm (ee n).target ∧
     (∀x∈(ee n).target,l ((ee n).symm x)=(n-Real.log (x 0),χ.symm (originalCylinderAxisCL x).2) ∧
       (l ((ee n).symm x)).1= -Real.log (Real.exp (-n)*x 0)) :=
   Tarr.mono (fun n h=>by
     refine ⟨?_,cB.trans h,eeI n,eeR n⟩
     intro x hx
     rw [eeS n] at hx
     exact hx.1)
 have rpos (x : W) (hx:x∈Cbuf) : 0<x 0 :=
   (show 0<Real.exp (-1)/2 by positivity).trans_le hx.1.1
 have aIn (x : W) (hx:x∈Cbuf) : actualEndFixedAlphaDirection x∈χ.target :=
   (chart hx.2).1
 obtain ⟨_,ev⟩ :=
   the_actual_smooth_final_section_and_its_literal_alpha_recut_have_their_own_native_scaled_height_derivative_and_physical_event_germ_on_each_late_compact_window
     adm t clock clockS k l b δ bd kt lk up D.P.eval j Γ Φ sm.continuous init grp inv zero
     σ sec i Cbuf cb ee ss kf ki eqv rec evChart rpos aIn (v0.mono cB)
 let σM : Q₀→M := fun q=>(σ q).val
 have σsmooth : ContMDiff CutModel STModel ∞ σM :=
   (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
 have sSm (n : ℝ) : ContMDiffOn NativeSpaceModel STModel ∞ (s n) (ee n).target :=
   σsmooth.comp_contMDiffOn (eeI n)
 have vSm (n : ℝ) : ContDiffOn ℝ ∞ (v n) (ee n).target := by
   have tx : ContMDiffOn NativeSpaceModel RModel ∞ (t ∘ s n) (ee n).target :=
     clockS.comp (sSm n) (fun y _=>(σ ((ee n).symm y)).property)
   have sx : ContDiffOn ℝ ∞ (t ∘ s n) (ee n).target := contMDiffOn_iff_contDiffOn.mp tx
   have orient (up' : Bool) :
       ContDiffOn ℝ ∞ (fun y=>orientedStationaryTime up' (t (s n y))) (ee n).target := by
     cases up' <;> first | exact sx | exact sx.neg
   exact contDiffOn_const.mul (orient up)
 have gf (p : Q₀) (y : W) : C₀.metric p y=S₀.nativeForm g p y := by
   rw [written]
   unfold RestActualNativeSection.nativeForm
   rw [same]
   rfl
 have base (n : ℝ) : S₀.lift ∘ (ee n).symm=s n :=
   congrArg (fun f : Q₀→M=>f ∘ (ee n).symm) same
 have realPos (n : ℝ) (x : W) (hx:x∈(ee n).target) :
     ∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (restMassActualNativeSpatialSectionPull (s n) g x) w := by
   let q := (ee n).symm x
   let cp := C₀.chart q
   have qe : q∈(ee n).source := (ee n).map_target hx
   have qc : q∈cp.source := C₀.memSource q
   have ex : (ee n) q=x := (ee n).right_inv hx
   let J := actualSpatialTransferMatrix (fderiv ℝ (cp ∘ (ee n).symm) x)
   have book := (one_actual_section_restricts_every_spacetime_bilinear_and_covector_by_the_same_true_scaled_end_columns
     S₀ (ee n) q q qe qc (eeI n) (cf q)).2.1 g
   change restMassActualNativeSpatialSectionPull (S₀.lift ∘ (ee n).symm) g ((ee n) q)=
     (actualSpatialTransferMatrix (fderiv ℝ (cp ∘ (ee n).symm) ((ee n) q))).transpose*
       S₀.nativeForm g q (cp q)*actualSpatialTransferMatrix (fderiv ℝ (cp ∘ (ee n).symm) ((ee n) q)) at book
   rw [ex,base n,←gf q (cp q)] at book
   change restMassActualNativeSpatialSectionPull (s n) g x=J.transpose*C₀.metric q (cp q)*J at book
   have det := (the_actual_scaled_section_det_and_scalar_come_from_its_same_original_positive_Gauss_metric_without_an_independent_scaled_positivity_price
     S₀ g (ee n) q (eeF n) (eeI n) (cf q) (ci q) (fun z _=>gf q z) (sym q) (pos q)).1 x ⟨hx,qc⟩
   change (restMassActualNativeSpatialSectionPull (S₀.lift ∘ (ee n).symm) g x).det=
     J.det^2*(C₀.metric q (cp q)).det ∧ 0<(restMassActualNativeSpatialSectionPull (S₀.lift ∘ (ee n).symm) g x).det at det
   have Jnz : J.det≠0 := by
     intro z
     have d₀ := det.1
     rw [z,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul] at d₀
     exact det.2.ne' d₀
   rw [book]
   exact actual_fixed_alpha_positive_congruence J (C₀.metric q (cp q)) Jnz (pos q (cp q) (cp.map_source qc))
 have writtenGraph := show ∀ᶠ n in atTop,ContDiffOn ℝ ∞ (v n) U₀ ∧ ContMDiffOn NativeSpaceModel STModel ∞ (s n) U₀ ∧
   (∀y∈U₀,(∃q,s n y=(σ q).val) ∧
     s n y=originalChargedScaledCorotatingEvent j i Γ Φ (Real.exp (-n))
       (originalChargedNativePhaseVector (v n y,actualEndFixedAlphaRadius y,χ (η n y))) ∧
     Φ (η n y,actualEndFixedAlphaRadius y*v n y)=χ.symm (actualEndFixedAlphaDirection y)) ∧
   (∀x∈U₀,∀z : Tangent,z≠0→0<spinPhysicalQuadratic (restMassActualNativeSpatialSectionPull (s n) g x) z) ∧
   (∀x∈U₀,∀i,let p:=fun y=>normCutSpatialPartial (v n) y i;
       |p x|≤L ∧ ∀j,|normCutSpatialPartial p x j|≤L) from by
   filter_upwards [Tarr,ev,price] with n row happen h
   have sub : U₀⊆(ee n).target := (inc.trans cB).trans row
   exact ⟨(vSm n).mono sub,(sSm n).mono sub,fun x hx=>(happen x (inc hx)).self_of_nhds,
     fun x hx=>realPos n x (sub hx),fun x hx=>(h x (cB (inc hx))).2.2.2⟩
 obtain ⟨⟨lim,limC,limP,conv⟩,J,Jn,est⟩ :=
   the_original_counted_extreme_end_and_the_very_same_two_buffered_height_jets_supply_every_measured_Dirac_price_without_an_extra_intrinsic_curvature_bound
     adm R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial driftField Φ read sm init ic grp inv iso per station comm static
     σ phase i K Kplus Kc Kpc buf (fun x hx=>(chart hx).2) s η v L Ln sec ss (v0.mono (inc.trans cB)) (dv0.mono inc) writtenGraph
 have compareCharts : ∀ᶠ n : ℝ in atTop,∀x∈W₀,
     (∀g' : MetricField M,restMassActualNativeSpatialSectionPull (s₀ n) g' x=
       restMassActualNativeSpatialSectionPull (s n) g' x) ∧
     (∀j : Ix3,sh (s₀ n x) (mfderiv NativeSpaceModel STModel (s₀ n) x (endUnitAxis j))=
       sh (s n x) (mfderiv NativeSpaceModel STModel (s n) x (endUnitAxis j))) ∧
     actualNativeFullScalarCurvature (h₀ n) x=
       actualNativeFullScalarCurvature (restMassActualNativeSpatialSectionPull (s n) g) x := by
   filter_upwards [Tarr,eventually_gt_atTop b] with n inside bn x hx
   obtain ⟨es,efn,ein,ew,rd,coord⟩ := cal n bn
   have oldx : x∈(e n).target := ew hx
   have newx : x∈(ee n).target := inside (cB (inc (WU hx)))
   let U := (e n).target∩(ee n).target
   have Uo : IsOpen U := (e n).open_target.inter (ee n).open_target
   have eq : EqOn (e n).symm (ee n).symm U := by
     intro y hy
     have q₁ := (e n).map_target hy.1
     have q₂ := (ee n).map_target hy.2
     rw [es] at q₁
     rw [eeS n] at q₂
     have sameImage : l ((e n).symm y)=l ((ee n).symm y) :=
       (coord y hy.1).trans (eeR n y hy.2).1.symm
     exact (l.left_inv q₁.1).symm.trans ((congrArg l.symm sameImage).trans (l.left_inv q₂.1))
   let q := (e n).symm x
   let cp := C₀.chart q
   have cpq : q∈cp.source := C₀.memSource q
   have qOld : q∈(e n).source := (e n).map_target oldx
   have eqx : (e n).symm x=(ee n).symm x := eq ⟨oldx,newx⟩
   have qNew : q∈(ee n).source := by
     change (e n).symm x∈(ee n).source
     rw [eqx]
     exact (ee n).map_target newx
   have atOld : (e n) q=x := (e n).right_inv oldx
   have atNew : (ee n) q=x := (congrArg (ee n) eqx).trans ((ee n).right_inv newx)
   have transEq : (cp ∘ (e n).symm)=ᶠ[𝓝 x](cp ∘ (ee n).symm) :=
     (Uo.eventually_mem ⟨oldx,newx⟩).mono (fun y hy=>congrArg cp (eq hy))
   have dJeq := congrArg actualSpatialTransferMatrix transEq.fderiv_eq
   have oldb := one_actual_section_restricts_every_spacetime_bilinear_and_covector_by_the_same_true_scaled_end_columns
     S₀ (e n) q q qOld cpq ein (cf q)
   have newb := one_actual_section_restricts_every_spacetime_bilinear_and_covector_by_the_same_true_scaled_end_columns
     S₀ (ee n) q q qNew cpq (eeI n) (cf q)
   refine ⟨?_,?_,?_⟩
   · intro g'
     have bo := oldb.2.1 g'
     have bn := newb.2.1 g'
     rw [atOld,dJeq] at bo
     rw [atNew,base n] at bn
     exact bo.trans bn.symm
   · intro j
     have bo := oldb.2.2 sh
     have bn := newb.2.2 sh
     rw [atOld,dJeq] at bo
     rw [atNew,base n] at bn
     exact congrFun (bo.trans bn.symm) j
   · have c₁ := (the_actual_scaled_section_det_and_scalar_come_from_its_same_original_positive_Gauss_metric_without_an_independent_scaled_positivity_price
       S₀ g (e n) q efn ein (cf q) (ci q) (fun z _=>gf q z) (sym q) (pos q)).2 q ⟨qOld,cpq⟩
     have c₂ := (the_actual_scaled_section_det_and_scalar_come_from_its_same_original_positive_Gauss_metric_without_an_independent_scaled_positivity_price
       S₀ g (ee n) q (eeF n) (eeI n) (cf q) (ci q) (fun z _=>gf q z) (sym q) (pos q)).2 q ⟨qNew,cpq⟩
     rw [atOld] at c₁
     rw [atNew,base n] at c₂
     exact c₁.trans c₂.symm
 refine ⟨⟨lim,limC,limP,?_⟩,J,Jn,?_⟩
 · intro ent hent
   filter_upwards [conv ent hent,compareCharts] with n h eq x hx
   change (lim x,restMassActualNativeSpatialSectionPull (s₀ n) g x)∈ent
   rw [(eq x hx).1 g]
   exact h x hx
 · filter_upwards [est,compareCharts] with n p eq x hx
   have q := eq x hx
   obtain ⟨bound,shift,scalar⟩:=p x hx
   refine ⟨fun j k=>?_,fun j=>?_,?_⟩
   · rw [q.1 B,q.1 Ω]
     exact bound j k
   · rw [q.2.1 j]
     exact shift j
   · rw [q.2.2]
     exact scalar

#print axioms the_original_counted_extreme_end_and_its_same_final_two_alpha_height_jets_supply_its_whole_measured_Dirac_end_and_no_separate_curvature_budget
end
end EMClassification.Tod3.C30RSeatFlux
