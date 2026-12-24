import C30RTod5TheTrueLateNativeExtremeZeroConsumesItsOwnFixedAlphaWindowWithTheExactComparisonLapseAndObserver
import C30RTod5OneActualExtremeFixedAlphaRoomChoosesItsAnalyticComparisonWindowAndExactOriginalOrbitBeforeEveryLateFilling
import C30RTod5TheSameActualExtremeCutGraphOwnsOneWholeLogBufferedFixedAlphaRoofAndItsCentralOriginalSphereIdentity
import C30RTod5TheWholeOriginalExtremeSphereReceivesItsSmallNativeLapseAndMeasuredTimeAngleOnTheSameAdmittedLateRootsR2

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Metric Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BoundedContinuousFunction Matrix.Norms.Elementwise BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₃" => (RModel.prod I₂)

universe uD
variable {M S C I:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [ChartedSpace E M][IsManifold STModel ∞ M][TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C][CompactSpace C][PreconnectedSpace C][Nonempty C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
local instance : ChartedSpace V Q := H.actualOrbitChartedSpace
local instance : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold

/-- The actual physical observer read at the uncut graph. This predicate contains
no comparison estimate, and its four-metric is the unchanged original sharp
pull in the same normalized material slots. -/
def C30RTod5SameExtremeSphereMaterialReader
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×C))(rot:StationaryFlow C)(Φ:C×ℝ→C)
    (σ ε s:ℝ)(u:Q→ℝ)(P:Set Q)(h:ℝ×C→ℝ)(i:C)(x:V):Prop:=
  let a:=chartAt Ω i
  let F:=c30rTod5CanonicalTravelSlots
  let time:=fun z:E=>σ*((F z).1/ε)
  let q:=fun z:E=>e.symm (-Real.log (ε*(F z).2.1),
    rot.eval (-((F z).1/ε)) (Φ (a.symm (F z).2.2,-((F z).2.1*(F z).1))))
  let Y:=fun z:E=>(N.product (time z,q z)).val
  let K:=restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s)
  let w:=fun y:V=>ε*h (-Real.log (ε*y 0),a.symm (y 1,y 2))
  let j:=actualGraphTiltedRepackImmersion w
  let z:=j x
  let n:=stationaryGraphNormalCoord K (actualGraphVerticalPhysicalSlope w) z
  q z∈P ∧ ContDiffAt ℝ ∞ w x ∧ ContMDiffAt NativeSpaceTimeModel CutModel ∞ q z ∧
    (∀ᶠ y in 𝓝 x,time (j y)=u (q (j y))) ∧ IsUnit (K z).det ∧ (K z).transpose=K z ∧
    chartB K z n n= -1 ∧ (∀v,chartB K z n (fderiv ℝ j x v)=0)

def c30rTod5SameExtremeSphereMaterialAngle
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×C))(rot:StationaryFlow C)(Φ:C×ℝ→C)
    (σ ε s:ℝ)(h:ℝ×C→ℝ)(i:C)(x:V):ℝ:=
  let a:=chartAt Ω i
  let F:=c30rTod5CanonicalTravelSlots
  let time:=fun z:E=>σ*((F z).1/ε)
  let q:=fun z:E=>e.symm (-Real.log (ε*(F z).2.1),
    rot.eval (-((F z).1/ε)) (Φ (a.symm (F z).2.2,-((F z).2.1*(F z).1))))
  let Y:=fun z:E=>(N.product (time z,q z)).val
  let K:=restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s)
  let w:=fun y:V=>ε*h (-Real.log (ε*y 0),a.symm (y 1,y 2))
  let z:=actualGraphTiltedRepackImmersion w x
  let n:=stationaryGraphNormalCoord K (actualGraphVerticalPhysicalSlope w) z
  chartB K z n (graphActualTemporalObserver K (axisRead 0) z)

set_option maxHeartbeats 0 in
/-- First fix the original Gaussian angular rooms. Each indexed item is
an already existing native root on its own true compact double. Its actual
buffer supplies a whole smooth roof; no proof assumes that roots already
exist at any other parameter. This permits both one fixed positive band
and the heterogeneous sequence of bands approaching zero. -/
theorem c30rTod5_every_admitted_cofinal_extreme_native_root_pays_its_own_whole_fixed_sphere_from_one_true_material_roof
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (D:I→Type uD)[∀v,TopologicalSpace (D v)][∀v,T2Space (D v)]
    [∀v,ChartedSpace V (D v)][∀v,IsManifold CutModel ∞ (D v)]
    (A:∀v,ActualSpatialMetricAtlas (D v))(Gfam:∀v,C30RTod5ActualSameFillingSharpFamily (A v))
    (P:∀v,OpenPartialHomeomorph Q (D v))(s:I→ℝ)(ss:∀v,s v∈Icc (0:ℝ) 1)
    (base:∀v,D v)(u:∀v,D v→ᵇℝ)(root:∀v,C30RTod5ActualNormalizedSharpZero (Gfam v) (base v) (s v) (u v))
    (inv:∀v p,ContMDiffOn 𝓘(ℝ,V) CutModel ∞ ((A v).chart p).symm ((A v).chart p).target)
    (lor:∀v p y,y∈((A v).chart p).target→∃L:E≃L[ℝ]E,∀z w,
       actualFillingPair4 ((Gfam v).G (s v) p y) z w=graphMinkowskiPair (L z) (L w))
    (gap:∀x∈H.outside,c30rOriginalF H x<1)
    (time:M→ℝ)(timeRead:∀p:H.actualOutsideOpen,N.product.symm p=(time p.val,H.actualOrbitProjection p))
    (e:OpenPartialHomeomorph Q (ℝ×C))(low b l η d R B:ℝ)
    (lb:l≤b)(bp:0≤b)(ηp:0<η)(Rp:0<R)(bd:Real.exp (-b)≤d)(cap:d*R≤η)(B0:0≤B)
    (et:e.target=Ioi low×ˢ(univ:Set C))
    (up:Bool)(J:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(rot:StationaryFlow C)
    (W:∀y:C,TangentSpace I₂ y)(T:C→ℝ→E→E)
    (rS:ContMDiff I₃ I₂ ∞ (fun q:ℝ×C=>rot.eval q.1 q.2))
    (φS:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (φ0:∀y,Φ (y,0)=y)(φa:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (flowW:∀y,IsMIntegralCurve (fun t=>Φ (y,t)) W)
    (γ:∀y,0<Γ y ∧ Γ y≤R)(iP:∀t y,Γ (rot.eval t y)=Γ y)(iΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,rot.eval s (Φ (y,t))=Φ (rot.eval s y,t))
    (es:ContMDiffOn I₃ CutModel ∞ e.symm e.target)
    (ai:∀i:C,ContMDiffOn I₂ I₂ ∞ (chartAt Ω i).symm (chartAt Ω i).target)
    (ε:I→ℝ)(cutIndex:I→ℕ)(ep:∀v,0<ε v)(ne:∀v,5*ε v<Real.exp (-b))
    (buf:∀v,∀z∈c30rTod5TrueExtremeFixedScaleLogWindow (ε v),∀y:C,
      (z,y)∈e.target ∧ e.symm (z,y)∈(P v).source)
    (bounds:∀v,∀z∈c30rTod5TrueExtremeFixedScaleLogWindow (ε v),∀y:C,
      |u v (P v (e.symm (z,y)))|≤B+17*(Real.exp (-z))^(-(1/2:ℝ)))
    (reg:∀v p y,p∈(P v).source→y∈(P v).source→y∈(extChartAt CutModel p).source→
      let k:=extChartAt CutModel p
      P v y∈((A v).chart (P v p)).source ∧ (A v).chart (P v p) (P v y)=k y ∧ ∀t:ℝ,
        ((Gfam v).nativeSharp (s v)).metricAt 0 (P v p) (actualAxisRepack.symm (t,k y))=
          c30rGSharpFromOriginal N Qe p (s v) (actualAxisRepack.symm (t,k y)))
    (tol pre:ℝ)(tp:0<tol)(prep:0<pre):
    let σ:=orientedStationaryTime up 1
    let U:=fun v q=>u v (P v q)
    let X:=fun i e₀=>originalChargedScaledCorotatingEvent J i Γ Φ e₀∘
      c30rTod5OriginalFixedAlphaCoordinateChange (chartAt Ω i) Φ (-1)
    let G:=fun i e₀ t=>restMassActualNativeSpacetimeTensorPull (X i e₀) (c30rGlobalSharpTensor Qe t)
    let Kprice:=fun (v:I)(q:Q)=>actualFillingCenteredNativePressure (A v) ((Gfam v).nativeSharp (s v)) 0
      (P v q) (u v∘((A v).chart (P v q)).symm)
    let lapse:=fun v q=>(c30rTod2OriginalStationaryComparisonL N Qe (s v) ((P v).symm (P v q)))^(1/3:ℝ) /
      Real.sqrt (Kprice v q)
    (∀r∈Ioo (0:ℝ) η,∀w:ℝ×C,∀t:ℝ,
      H.flow.eval t (J r w)=J r (w.1+σ*t,rot.eval (σ*t) w.2))→
    (∀z>l,∀y,(N.product (0,e.symm (z,y))).val=J (Γ y*Real.exp (-z)) (-Real.exp z,Φ (y,z)))→
    (∀v,∀r∈Ioo (0:ℝ) d,∀t:ℝ,∀y:C,∃i:C,y∈(chartAt Ω i).source ∧
       let q:=originalChargedNativePhaseVector (t,r,(chartAt Ω i) y)
       let X₁:=originalChargedScaledCorotatingEvent J i Γ Φ 1
       let w:=mfderiv I₂ I₂ (chartAt Ω i) y (W y)
       let v₁:=mfderiv NativeSpaceTimeModel STModel X₁ q (originalSharpExtremeTimeMinusDriftTangent r w)
       c30rGlobalSharpTensor Qe (s v) (X₁ q) v₁ v₁<0)→
    (∀i:C,let a:=chartAt Ω i
      let p:=c30rTod5ExtremeRatioOneSpatialFoot (a i)
      ∃(O:Opens E)(d₁ L₀ L₁ ν l₁ m B₁ H₁:ℝ),
      0<d₁ ∧ 0≤L₀ ∧ 0≤L₁ ∧ 0<ν ∧ 0<l₁ ∧ 0<m ∧ 0≤B₁ ∧ 1≤H₁ ∧
      actualAxisRepack.symm (0,p)∈O ∧
      (O:Set E)⊆c30rTod5OriginalFixedAlphaCoordinateRoom a Φ (-1)∩(axisRead 1) ⁻¹' Ioo (1/4:ℝ) 4 ∧
      ∀e₀∈Ioo (0:ℝ) d₁,
        (∀z∈O,c30rOriginalF H (X i e₀ z)≤1/2) ∧
        ∀t∈Icc (0:ℝ) 1,
        (∀k l:Ix4,ContDiffOn ℝ ∞ (fun z=>G i e₀ t z k l) O) ∧
        (∀k l:Ix4,∀n:ℕ,n≤2→∀z∈O,‖iteratedFDeriv ℝ n (fun w=>G i e₀ t w k l) z‖≤L₀) ∧
        ∀z∈O,(G i e₀ t z).det≤ -ν ∧ (G i e₀ t z).transpose=G i e₀ t z ∧
          (∃L:E≃L[ℝ]E,∀u v,chartB (G i e₀ t) z u v=graphMinkowskiPair (L u) (L v)) ∧
          G i e₀ t z 0 0≤ -m ∧ l₁≤graphActualClockSquare (G i e₀ t) (axisRead 0) z ∧
          graphMatrixPrice (G i e₀ t z)⁻¹ L₁ ∧ ‖(G i e₀ t z)⁻¹‖≤L₁ ∧
          mfderiv NativeSpaceTimeModel STModel (X i e₀) z (T i e₀ z)=H.T (X i e₀ z) ∧
          |T i e₀ z 0|≤e₀ ∧ ‖T i e₀ z‖≤B₁ ∧
          0<c30rGlobalL Qe t (X i e₀ z) ∧ (c30rGlobalL Qe t (X i e₀ z))^(1/3:ℝ)≤H₁)→
    ∃h:I→ℝ×C→ℝ,
      let sphere:=fun ρ:ℝ=>{q:Q|q∈e.source ∧ (e q).1= -Real.log ρ}
      let moved:=fun v q=>Φ (rot.eval (σ*U v q) (e q).2,ε v*(σ*U v q))
      let w:=fun v i (x:V)=>ε v*h v (-Real.log (ε v*x 0),(chartAt Ω i).symm (x 1,x 2))
      let z:=fun v i x=>actualGraphTiltedRepackImmersion (w v i) x
      let F:=c30rTod5CanonicalTravelSlots
      let q:=fun v i (z:E)=>e.symm (-Real.log (ε v*(F z).2.1),
        rot.eval (-((F z).1/ε v)) (Φ ((chartAt Ω i).symm (F z).2.2,-((F z).2.1*(F z).1))))
      let t:=fun v (z:E)=>σ*((F z).1/ε v)
      ∃δ>0,δ≤pre ∧ ∀ρ∈Ioo (0:ℝ) δ,∃(n:ℕ)(M₀:ℝ),1≤M₀ ∧
        ∀v,n≤cutIndex v→ε v=ρ→∀p∈sphere ρ,
          |lapse v p|<tol ∧ c30rOriginalF H (N.product (U v p,p)).val≤1/2 ∧
          c30rOriginalF H (N.product (0,p)).val≤1/2 ∧
          ∃i:C,moved v p∈(chartAt Ω i).source ∧
            let x:=c30rTod5ExtremeRatioOneSpatialFoot (chartAt Ω i (moved v p))
            C30RTod5SameExtremeSphereMaterialReader N Qe e rot Φ σ (ε v) (s v) (U v) (P v).source (h v) i x ∧
            |c30rTod5SameExtremeSphereMaterialAngle N Qe e rot Φ σ (ε v) (s v) (h v) i x|≤M₀ ∧
            q v i (z v i x)=p ∧ t v (z v i x)=U v p ∧ fderiv ℝ (t v) (z v i x)=(σ/ε v)•axisRead 0:=by
  classical
  intro σ U X G Kprice lapse flight event travel raw
  have sig:σ^2=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
  have roof(v:I):=
    c30rTod5_each_true_retained_extreme_compact_zero_gives_its_one_same_smooth_fixed_alpha_roof_in_the_buffer_of_every_earlier_fixed_comparison_sphere
      N Qe (A v) (Gfam v) (P v) (s v) (base v) (u v) (root v) (inv v)
      (by
        intro p y hy
        obtain ⟨L,Lread⟩:=lor v p y hy
        refine ⟨L,?_⟩
        intro z w
        have slot:((Gfam v).nativeSharp (s v)).metricAt 0 p (actualAxisRepack.symm (0,y))=
            (Gfam v).G (s v) p y:=(Gfam v).nativeSharpReadsAllOriginalMetricSlots (s v) 0 p y
        rw [chartB_eval,slot]
        calc
          _ = actualFillingPair4 ((Gfam v).G (s v) p y) w z := by
            simp only [actualFillingPair4,Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = graphMinkowskiPair (L w) (L z) := Lread w z
          _ = graphMinkowskiPair (L z) (L w) := by simp only [graphMinkowskiPair,mul_comm])
      time timeRead e b l η d R bd lb bp Rp cap up J Γ Φ rot W
      rS φS φ0 φa flowW γ iP iΦ comm (ε v) (ep v) (ne v) (buf v) B B0
      flight event (travel v) es (reg v) (bounds v)
  choose h hs roofExact implicit hbound ratio central using roof
  refine ⟨h,?_⟩
  let room:=fun v i x=>C30RTod5SameExtremeSphereMaterialReader N Qe e rot Φ σ (ε v) (s v) (U v) (P v).source (h v) i x
  let angle:=fun v i x=>c30rTod5SameExtremeSphereMaterialAngle N Qe e rot Φ σ (ε v) (s v) (h v) i x
  apply c30rTod5_the_original_extreme_comparison_sphere_at_one_fixed_radius_has_all_its_native_lapses_and_receiving_angles_for_every_admitted_late_root
    N Qe e rot Φ φ0 φa σ sig ε cutIndex U h lapse angle room pre tol prep tp
  · intro v p hp z y
    simpa only [z,neg_neg,Real.exp_log (ep v)] using central v y
  · intro i
    let a:=chartAt Ω i
    let p:=c30rTod5ExtremeRatioOneSpatialFoot (a i)
    obtain ⟨O,d₁,L₀,L₁,ν,l₁,m,B₁,H₁,d₁p,L₀p,L₁p,νp,l₁p,mp,B₁p,H₁p,pO,Oo,window⟩:=raw i
    obtain ⟨V₀,d₂,d₂p,d₁₂,pV,Vdef,physical,r,rp,rV,m₀,m₀p,M₀,M₀p,comparison⟩:=
      c30rTod5_an_original_extreme_angular_foot_owns_its_whole_true_comparison_room_and_the_exact_unscaled_product_events_for_all_admitted_roofs
        N Qe e J Γ Φ rot low l σ η R sig ηp Rp γ iP iΦ comm flight event et i (ai i) φS rS
        (T i) O (c30rTod5OriginalExtremeScaleHeightModulus B)
        (c30rTod5_the_actual_extreme_scale_height_modulus_vanishes_at_the_original_zero_scale B) d₁ L₀ L₁ m l₁ B₁ H₁ ν
        d₁p L₀p L₁p mp l₁p B₁p H₁p νp es Oo pO (by
          intro e₀ he t ht
          obtain ⟨ds,jet,point⟩:=(window e₀ he).2 t ht
          refine ⟨ds,jet,?_⟩
          intro z hz
          obtain ⟨det,sym,L,tm,clk,ip,ipn,_k,Tt,Tn,Lp,Lb⟩:=point z hz
          exact ⟨det,sym,L,tm,clk,ip,ipn,Tt,Tn,Lp,Lb⟩)
    obtain ⟨d₃,d₃small,test⟩:=comparison tol tp
    refine ⟨r,rp,d₃,d₃small.1,M₀,M₀p,?_⟩
    intro ρ hr
    refine ⟨0,?_⟩
    intro v _ hv x hx
    have ep₃:ε v∈Ioo (0:ℝ) d₃:=hv.symm ▸ hr
    have ep₂:ε v∈Ioo (0:ℝ) d₂:=⟨ep₃.1,ep₃.2.trans d₃small.2⟩
    have ep₁:ε v∈Ioo (0:ℝ) d₁:=⟨ep₃.1,ep₂.2.trans_le d₁₂⟩
    have rows:=(window (ε v) ep₁).2 (s v) (ss v)
    have geom(z:E)(hz:z∈O):=
      physical (ε v) ep₂ z hz
    have chartData(z:E)(hz:z∈O):=
      rows.2.2 z hz
    have retained:e.symm '' (c30rTod5TrueExtremeFixedScaleLogWindow (ε v)×ˢ(univ:Set C))⊆(P v).source:=by
      rintro _ ⟨y,hy,rfl⟩
      exact (buf v y.1 hy.1 y.2).2
    have eval:=
      c30rTod5_the_actual_late_normalized_extreme_zero_and_its_own_retained_roof_pay_the_native_lapse_and_true_time_angle_in_the_fixed_physical_comparison_ball
        N Qe (A v) (Gfam v) (P v) (s v) (ss v) (base v) (u v) (root v) (inv v) (lor v) gap
        a e Φ rot σ (ε v) B sig (ep v) (X i (ε v)) (T i (ε v)) O V₀ (h v)
        (c30rTod5TrueExtremeFixedScaleLogWindow (ε v)) p r m₀ M₀ tol rV
        (fun _ h=>Vdef ▸ h) (ratio v) retained (ai i) (hs v)
        (fun z hz y=>⟨implicit v z hz y,hbound v z hz y⟩) (reg v)
        (fun z hz=>⟨⟨(Oo hz).2.1.le,(Oo hz).2.2.le⟩,(geom z hz).2.2.1,(geom z hz).2.2.2.1,(geom z hz).2.2.2.2⟩)
        rows.1
        (fun z hz=>⟨isUnit_iff_ne_zero.mpr ((chartData z hz).1.trans_lt (neg_lt_zero.mpr νp)).ne,(chartData z hz).2.1⟩)
        (fun z hz=>(chartData z hz).2.2.2.2.2.2.2.1)
        (fun z hz=>⟨(chartData z hz).2.2.1,(chartData z hz).2.2.2.1.trans_lt (neg_lt_zero.mpr mp)⟩)
        (test (ε v) ep₃ (s v) (ss v) _)
    obtain ⟨zO,qP,_price,Nb,_reserve,θ,same,hg,wd,unit,orth,book⟩:=eval x hx
    let w:=fun y:V=>ε v*h v (-Real.log (ε v*y 0),a.symm (y 1,y 2))
    let z:=actualGraphTiltedRepackImmersion w x
    have fX:c30rOriginalF H (X i (ε v) z)≤1/2:=(window (ε v) ep₁).1 z zO
    have fY:=(congrArg (fun z:M=>c30rOriginalF H z) (geom z zO).2.2.2.2).symm.trans_le fX
    have Kg:=(same zO)
    have detS:=isUnit_iff_ne_zero.mpr ((chartData z zO).1.trans_lt (neg_lt_zero.mpr νp)).ne
    have symS:=(chartData z zO).2.1
    have dY:=(congrArg (fun A:Matrix Ix4 Ix4 ℝ=>IsUnit A.det) Kg).mp detS
    have sY:=(congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A.transpose=A) Kg).mp symS
    exact ⟨⟨qP,wd,(book z zO).2.2.1,hg,dY,sY,unit,orth⟩,Nb,fY,θ⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_admitted_cofinal_extreme_native_root_pays_its_own_whole_fixed_sphere_from_one_true_material_roof
