import C30RTod5TheSameFixedAlphaExtremeRoofFromARealNativeRootPaysItsPhysicalMaximalLawAndBaseLapseWithoutOneMoreReread

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Metric C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₃" => (RModel.prod I₂)
variable {M S D C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
    [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
    [TopologicalSpace D][T2Space D][ChartedSpace V D][IsManifold CutModel ∞ D]
    [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- The analytic comparison price is selected on one original Gaussian
room before this particular compact zero is considered. The same actual
native height and its same whole-angle roof then pay the physical
comparison lapse and the true angular observation at their own point. -/
theorem c30rTod5_the_actual_late_normalized_extreme_zero_and_its_own_retained_roof_pay_the_native_lapse_and_true_time_angle_in_the_fixed_physical_comparison_ball
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A)
    (P:OpenPartialHomeomorph Q D)(s:ℝ)(ss:s∈Icc (0:ℝ) 1)
    (base:D)(u:D→ᵇℝ)(root:C30RTod5ActualNormalizedSharpZero F base s u)
    (inv:∀p,ContMDiffOn 𝓘(ℝ,V) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (lor:∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v w,
      actualFillingPair4 (F.G s p y) v w=graphMinkowskiPair (L v) (L w))
    (gap:∀x∈H.outside,c30rOriginalF H x<1)
    (a:OpenPartialHomeomorph C Ω)(e:OpenPartialHomeomorph Q (ℝ×C))
    (Φ:C×ℝ→C)(rot:StationaryFlow C)(σ ε B:ℝ)(sig:σ^2=1)(ep:0<ε)
    (X:E→M)(T:E→E)(O:Opens E)(U:Opens V)(h:ℝ×C→ℝ)(D₀:Set ℝ)
    (p₀:V)(r m M₀ tol:ℝ)(inside:ball p₀ r⊆U):
    letI:=H.actualOrbitChartedSpace
    let f:=c30rTod5CanonicalTravelSlots
    let depth:=fun x:V=> -Real.log (ε*x 0)
    let α:=fun x:V=>a.symm (x 1,x 2)
    let w:=fun x:V=>ε*h (depth x,α x)
    let time:=fun z:E=>σ*((f z).1/ε)
    let q:=fun z:E=>e.symm (-Real.log (ε*(f z).2.1),
      rot.eval (-((f z).1/ε)) (Φ (a.symm (f z).2.2,-((f z).2.1*(f z).1))))
    let Y:=fun z:E=>(N.product (time z,q z)).val
    let G:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)
    let K:=restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s)
    let j:=actualGraphTiltedRepackImmersion w
    let W:=actualGraphVerticalPhysicalSlope w
    let n:=stationaryGraphNormalCoord K W∘j
    let b:=fun x:V=>P (q (j x))
    let price:=fun x:V=>actualFillingCenteredNativePressure A (F.nativeSharp s) 0 (b x) (u∘(A.chart (b x)).symm)
    let L:=fun x:V=>c30rTod2OriginalStationaryComparisonL N Qe s (P.symm (b x))
    ((U:Set V)⊆{x:V|x 0∈Ioo (1/4:ℝ) 4 ∧ (x 1,x 2)∈a.target})→
    (∀r∈Icc (1/4:ℝ) 4,-Real.log (ε*r)∈D₀)→
    (e.symm '' (D₀×ˢ(univ:Set C))⊆P.source)→
    ContMDiffOn I₂ I₂ ∞ a.symm a.target→
    ContMDiffOn I₃ RModel ∞ h (D₀×ˢ(univ:Set C))→
    (∀d∈D₀,∀y:C,let f:=h (d,y)
      f=σ*u (P (e.symm (d,rot.eval (-f) (Φ (y,-(Real.exp (-d)*f)))))) ∧
      |f|≤B+17*(Real.exp (-d))^(-(1/2:ℝ)))→
    (∀p y,p∈P.source→y∈P.source→y∈(extChartAt CutModel p).source→
      let a:=extChartAt CutModel p
      P y∈(A.chart (P p)).source ∧ A.chart (P p) (P y)=a y ∧ ∀t:ℝ,
        (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,a y))=
          c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,a y)))→
    (∀z∈O,(f z).2.1∈Icc (1/4:ℝ) 4 ∧ ContDiffAt ℝ ∞ time z ∧
      ContMDiffAt NativeSpaceTimeModel CutModel ∞ q z ∧ X z=Y z)→
    (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)→
    (∀z∈O,IsUnit (G z).det ∧ (G z).transpose=G z)→
    (∀z∈O,mfderiv NativeSpaceTimeModel STModel X z (T z)=H.T (X z))→
    (∀z∈O,(∃L:E≃L[ℝ]E,∀v w,chartB G z v w=graphMinkowskiPair (L v) (L w))∧G z 0 0<0)→
    (c30rTod5GenuineLocalMaximalExtremeRoof K w U O→
      (∀x∈U,|w x|≤c30rTod5OriginalExtremeScaleHeightModulus B ε)→
      ∀x∈ball p₀ r,j x∈O ∧ m≤stationaryGraphPressure K W (j x) ∧
        (c30rGlobalL Qe s (Y (j x)))^(1/3:ℝ)*|chartB K (j x) (n x) (T (j x))|<tol ∧
        |chartB K (j x) (n x) (graphActualTemporalObserver K (axisRead 0) (j x))|≤M₀)→
    ∀x∈ball p₀ r,j x∈O ∧ q (j x)∈P.source ∧ 0<price x ∧
      |(L x)^(1/3:ℝ)/Real.sqrt (price x)|<tol ∧
      m≤stationaryGraphPressure K W (j x) ∧
      |chartB K (j x) (n x) (graphActualTemporalObserver K (axisRead 0) (j x))|≤M₀ ∧
      EqOn G K O ∧
      (∀ᶠ y in 𝓝 x,time (j y)=u (P (q (j y)))) ∧
      ContDiffAt ℝ ∞ w x ∧
      chartB K (j x) (n x) (n x)= -1 ∧
      (∀v,chartB K (j x) (n x) (fderiv ℝ j x v)=0) ∧
      (∀z∈O,q z∈P.source ∧ ContDiffAt ℝ ∞ time z ∧
        ContMDiffAt NativeSpaceTimeModel CutModel ∞ q z ∧ X z=Y z):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro f depth α w time q Y G K j W n b price L Ur radius retained ai hs hdata reg geom gs gd kill lz window
  have UD(x:V)(hx:x∈U):depth x∈D₀:=
    radius (x 0) ⟨(Ur hx).1.1.le,(Ur hx).1.2.le⟩
  have book(z:E)(hz:z∈O):q z∈P.source ∧ ContDiffAt ℝ ∞ time z ∧
      ContMDiffAt NativeSpaceTimeModel CutModel ∞ q z ∧ X z=Y z:=by
    obtain ⟨zRatio,dt,dq,event⟩:=geom z hz
    have mem:q z∈e.symm '' (D₀×ˢ(univ:Set C)):=by
      let y:=rot.eval (-((f z).1/ε)) (Φ (a.symm (f z).2.2,-((f z).2.1*(f z).1)))
      exact ⟨(-Real.log (ε*(f z).2.1),y),⟨radius _ zRatio,mem_univ _⟩,rfl⟩
    exact ⟨retained mem,dt,dq,event⟩
  let R(i:Ix3):V→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) i
  have rc:ContDiff ℝ ∞ (fun x:V=>x 0):=(R 0).contDiff
  have zc:ContDiff ℝ ∞ (fun x:V=>(x 1,x 2)):=(R 1).contDiff.prodMk (R 2).contDiff
  have rp(x:V)(xu:x∈U):0<ε*x 0:=mul_pos ep ((by norm_num : (0:ℝ)≤1/4).trans_lt (Ur xu).1.1)
  have dc:ContDiffOn ℝ ∞ depth U:=
    ((contDiffOn_const.mul rc.contDiffOn).log (fun x hx=>(rp x hx).ne')).neg
  have dm:ContMDiffOn CutModel RModel ∞ depth U:=contMDiffOn_iff_contDiffOn.mpr dc
  have zm:ContMDiffOn CutModel I₂ ∞ (fun x:V=>(x 1,x 2)) U:=contMDiffOn_iff_contDiffOn.mpr zc.contDiffOn
  have am:ContMDiffOn CutModel I₂ ∞ α U:=ai.comp zm (fun x hx=>(Ur hx).2)
  have hm:ContMDiffOn CutModel RModel ∞ (fun x=>h (depth x,α x)) U:=
    hs.comp (dm.prodMk am) (fun x hx=>⟨UD x hx,mem_univ _⟩)
  have ws:ContDiffOn ℝ ∞ w U:=contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp hm)
  have hU:∀x∈U,let d:=depth x;let y:=α x;let f:=h (d,y)
      f=σ*u (P (e.symm (d,rot.eval (-f) (Φ (y,-(Real.exp (-d)*f)))))) ∧
      |f|≤B+17*(Real.exp (-d))^(-(1/2:ℝ)):=fun x hx=>hdata (depth x) (UD x hx) (α x)
  obtain ⟨zero,small,Nb,sameTensor,rootGerm⟩:=
    c30rTod5_the_unchanged_extreme_compact_root_and_its_own_scaled_whole_angle_height_give_the_true_local_comparison_roof_and_native_base_lapse
      N Qe A F P s ss base u root inv lor gap a e Φ rot σ ε B sig ep X T O U h
      (fun x hx=>(Ur hx).1) ws hU reg book gs gd kill lz
  intro x hx
  obtain ⟨zO,Pm,phys,ang⟩:=window zero small x hx
  obtain ⟨pricePos,read⟩:=Nb x (inside hx) zO
  obtain ⟨_,unit,orth,_,_⟩:=zero.2 x (inside hx) zO
  exact ⟨zO,(book (j x) zO).1,pricePos,read.trans_lt phys,Pm,ang,sameTensor,
    rootGerm x (inside hx) zO,ws.contDiffAt (U.isOpen.mem_nhds (inside hx)),unit,orth,book⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_late_normalized_extreme_zero_and_its_own_retained_roof_pay_the_native_lapse_and_true_time_angle_in_the_fixed_physical_comparison_ball
