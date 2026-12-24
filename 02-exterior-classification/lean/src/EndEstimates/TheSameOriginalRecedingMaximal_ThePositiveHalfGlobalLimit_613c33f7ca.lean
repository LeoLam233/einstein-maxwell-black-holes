import C30RTod6TheSameActualFiniteEndCanUseOnePositivePhysicalScaleForAllBufferedAnnuliInASingleCompactWindowEvenAsTheyApproachTheOriginalMissingRim
import C30RTod6ThePhysicalRecedingEndFillingsPayTheWholeOriginalBufferedAnnulusAtOneIndexWithNoPerPointNormalOrAnglePremises
import C30RTod6TheActualMovingCentersTransferEveryOriginalMetricEntryAndBothClockFloorsToTheWholeBufferedFiniteRadiusWindow
import C30RTod6TheActualMaximalFillingsWithTheirOwnMeasuredTimeAnglesAndOriginalZeroGaugeSelectOneSmoothPuncturedEndWithoutExternalAnalyticReceipts
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford
open TopologicalSpace
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C]

/-- Native geometric data of one actual exhaustion on its own end page.
Only the intrinsic unit normal and curvature trace of the given fillings
are supplied; no affine-clock cost, lower pressure, derivative price,
convergence of the normals, or second re-centred maximality is assumed. -/
structure C30RTod6OriginalUncutPhysicalFillingGeometry (G:ℝ→Cov2)(s:ℕ→ℝ)(u:ℕ→V→ℝ) where
 space:Set (ℝ×E)
 openSpace:IsOpen space
 smooth:∀i k:Ix4,ContDiffOn ℝ ∞ (fun q:ℝ×E=>G q.1 q.2 i k) space
 det:∀q∈space,(G q.1 q.2).det<0
 sym:∀q∈space,(G q.1 q.2).transpose=G q.1 q.2
 lor:∀q∈space,∃L:E≃L[ℝ]E,∀a b,chartB (G q.1) q.2 a b=graphMinkowskiPair (L a) (L b)
 uncut:ℕ→Set V
 openUncut:∀n,IsOpen (uncut n)
 observer:ℕ→V→E
 event:∀n,MapsTo (fun x=>(s n,actualGraphTiltedRepackImmersion (u n) x)) (uncut n) space
 graphS:∀n,ContDiffOn ℝ ∞ (u n) (uncut n)
 obsS:∀n,ContDiffOn ℝ ∞ (observer n) (uncut n)
 intrinsic:∀n,∀x∈uncut n,let g:=G (s n);let j:=actualGraphTiltedRepackImmersion (u n);let v:=observer n
   IsUnit (actualGraphImmersionNativeH g j x).det ∧ chartB g (j x) (v x) (v x)= -1 ∧
   (∀w,chartB g (j x) (v x) (fderiv ℝ j x w)=0) ∧ chartB g (j x) (v x) (eAxis 0)<0 ∧
   actualGraphImmersionMaximalGauge g j v x=0

private theorem originalCentralAxisIsInTheWholeMaterialRectangle (B R A t:ℝ)(rp:0<R)(ap:0<A)(height:|t|≤B):
 actualAxisRepack.symm (t,endUnitAxis 0)∈c30rTod5ClosedRectangularPhysicalComparisonBox B R A:=by
 change t∈Icc (-B) B ∧ (endUnitAxis 0) 0∈Icc (Real.exp (-R)) (Real.exp R) ∧ (endUnitAxis 0) 1∈Icc (-A) A ∧ (endUnitAxis 0) 2∈Icc (-A) A
 have h0:(endUnitAxis 0) 0=1:=by simp [endUnitAxis]
 have h1:(endUnitAxis 0) 1=0:=by simp [endUnitAxis]
 have h2:(endUnitAxis 0) 2=0:=by simp [endUnitAxis]
 rw [h0,h1,h2]
 exact ⟨abs_le.mp height,⟨Real.exp_le_one_iff.mpr (by linarith only [rp]),Real.one_le_exp_iff.mpr rp.le⟩,⟨neg_nonpos.mpr ap.le,ap.le⟩,⟨neg_nonpos.mpr ap.le,ap.le⟩⟩

private theorem originalCompactPositiveNormalizedInterval (K:Set V)(ck:IsCompact K)(ne:K.Nonempty)(pos:∀x∈K,0<x 0):
 ∃lo hi:ℝ,0<lo ∧ 0<hi ∧ ∀x∈K,lo≤x 0 ∧ x 0≤hi:=by
 have read:Continuous (fun x:V=>x 0):=PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0
 obtain ⟨x,hx,low⟩:=ck.exists_isMinOn (f:=fun x:V=>x 0) ne read.continuousOn
 obtain ⟨y,hy,high⟩:=ck.exists_isMaxOn (f:=fun x:V=>x 0) ne read.continuousOn
 exact ⟨x 0,y 0,pos x hx,pos y hy,fun z hz=>⟨low hz,high hz⟩⟩

private theorem fixedTrueAnalyticFiber6 (q:ℝ)(W:Set (ℝ×E))(f:ℝ×E→ℝ)(sm:ContDiffOn ℝ ∞ f W):
 ContDiffOn ℝ ∞ (fun y=>f (q,y)) ((fun y:E=>(q,y)) ⁻¹' W):=by
 let p:E→ℝ×E:=fun y=>(q,y)
 have cs:ContDiff ℝ ∞ p:=contDiff_const.prodMk contDiff_id
 exact sm.comp cs.contDiffOn (fun _ hz=>hz)

attribute [local irreducible] chartB graphActualClockSquare graphActualTemporalObserver stationaryGraphNormalCoord stationaryGraphPressure

/-- Create, rather than assume, the geometric measurement record consumed by
punctured compactness. A single scale and index suffice for a whole buffered
ball, at all of its heights. Its genuine original four-metric and the one
normalized field of the actual unmodified fillings give every clock, pressure
and angular operand. The real retreating radial wall may be nonmonotone. -/
theorem c30rTod6_the_actual_original_finite_end_atlas_and_just_the_one_receding_family_of_geometric_maximal_fillings_produce_their_measured_full_annulus_including_its_clock_floor_and_all_buffered_normal_angles
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)
 (θ:C→OpenPartialHomeomorph C Ω)(X:C→E→M)(g:C→ℝ→Cov2)(O:C→Opens E)(near:C→Set C)
 (κ μ ν B:ℝ)(Bnon:0≤B)(source:∀i,near i⊆(θ i).source)
 (book:c30rTod6ThisActualCompactFiniteGravityEndHasOneUniformCentralSlopePrice H Q θ X g O near κ μ ν B):
 ∀p₀:C,∃i:C,p₀∈near i ∧ ∀Kcap:Set V,IsCompact Kcap→∃S₀:Set V,IsCompact S₀ ∧
 (∃R A:ℝ,0<R ∧ 0<A ∧ S₀=(fun q:V×V=>c30rTod6TrueRindlerSpatialRecenter (q.1 0) (q.1 1,q.1 2) q.2) ''
 (Kcap ×ˢ {y:V| |c30rTod5FiniteComparisonLog R y|≤R ∧ |y 1|≤A ∧ |y 2|≤A})) ∧
 ∃ε₀>0,∀ε∈Ioc (0:ℝ) ε₀,
 ∀(z:V)(r:ℝ),0<r→closedBall z (2*r)⊆Kcap→(∀x∈closedBall z (2*r),0<x 0)→
 let G:=fun a=>c30rTod6OriginalPhysicalPositiveZoom (X i) (c30rGlobalSharpTensor Q a) μ ν κ ε ((θ i) p₀)
 ∀(δ:ℝ)(s:ℕ→ℝ)(u:ℕ→V→ℝ)(F:C30RTod6OriginalUncutPhysicalFillingGeometry G s u),
 (∀n,s n∈Icc δ 1)→0≤δ→
 (∀v∈Icc δ 1,∀x∈closedBall z (2*r),∀t:ℝ,|t|≤B→(v,actualAxisRepack.symm (t,x))∈F.space)→
 ∀(wall:ℕ→ℝ),Tendsto wall atTop (𝓝 0)→
 (∀n,∀q∈S₀,0<q 0→wall n<ε*(q 0)→q∈F.uncut n)→(∀n,∀q∈S₀,0<q 0→q∈F.uncut n→|u n q|≤B)→
 ∃a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u,
 a.z=z ∧ a.R=r ∧ a.H=B:=by
 classical
 obtain ⟨I,V₀,τ,m,ca,tp,mp,localBook,chain⟩:=c30rTod6_the_original_physical_finite_end_book_has_one_common_scale_for_the_positive_parts_of_all_moving_windows_inside_a_single_compact_angular_and_radial_cap_including_windows_approaching_its_zero_face H Q θ X g O near κ μ ν B source book
 intro p₀
 obtain ⟨i,_,pi,loc⟩:=chain p₀
 refine ⟨i,(localBook i).2.2.2 pi,?_⟩
 intro Kcap capCompact
 let ce:=(2*κ)⁻¹
 let R:=1+(2*B+2)/ce
 let Ang:=1+(2*B+2)/(ca i)
 let φ:=c30rTod5TrueRectangularLogWallClock ce (ca i) (B+1)
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R Ang
 obtain ⟨a,b,c,L,Rp,Ap,a0,_,_,_,allPrices⟩:=loc
 let box:Set V:={y:V| |c30rTod5FiniteComparisonLog R y|≤R ∧ |y 1|≤Ang ∧ |y 2|≤Ang}
 let moved:V×V→V:=fun q=>c30rTod6TrueRindlerSpatialRecenter (q.1 0) (q.1 1,q.1 2) q.2
 have slot(i:Ix3):Continuous (fun q:V×V=>q.1 i):=(PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) i).comp continuous_fst
 have moveC:Continuous moved:=(((slot 1).smul (continuous_const (y:=endUnitAxis 1))).add ((slot 2).smul (continuous_const (y:=endUnitAxis 2)))).add ((slot 0).smul continuous_snd)
 obtain ⟨_,bc,_,_,_,_,coords,_⟩:=c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box R Ang Rp Ap
 let S₀:=moved '' (Kcap×ˢbox)
 have bigc:IsCompact S₀:=(capCompact.prod bc).image moveC
 obtain ⟨ε₀,ep,all⟩:=allPrices Kcap capCompact
 refine ⟨S₀,bigc,⟨R,Ang,Rp,Ap,rfl⟩,ε₀,ep,?_⟩
 intro ε he z r rp small pos
 let K:=closedBall z (2*r)
 have kc:IsCompact K:=isCompact_closedBall _ _
 have mid:z∈K:=mem_closedBall_self (by linarith only [rp])
 obtain ⟨lo,hi,lp,hip,bounds⟩:=originalCompactPositiveNormalizedInterval K kc ⟨z,mid⟩ pos
 let a₀:Ω:=(θ i) p₀
 let G:=fun v=>c30rTod6OriginalPhysicalPositiveZoom (X i) (c30rGlobalSharpTensor Q v) μ ν κ ε a₀
 let geo:=fun (x:V)(hx:x∈K)=>(all ε he x (small hx) (pos x hx)).2
 obtain ⟨C₀,cc,kc₀,exactC,prepare⟩:=
   c30rTod6_one_compact_family_of_real_uncut_positive_fillings_pays_its_geometric_normal_angle_and_original_maximality_at_every_point_of_the_entire_same_closed_buffer H Q (X i) (g i) (O i) μ ν κ ε a₀ K kc pos B R Ang m Rp Ap φ
    (fun x hx=>⟨(geo x hx).1,fun v hv=>((geo x hx).2 v hv).2⟩)
 have sameCap:C₀⊆S₀:=by
   intro q hq
   obtain ⟨x,hx,y,hy,e⟩:=exactC q hq
   exact ⟨(x,y),⟨small hx,hy⟩,e⟩
 intro _ δ s u F sp dp inRoom wall tends covers heights
 have sf(n:ℕ):s n∈Icc (0:ℝ) 1:=⟨dp.trans (sp n).1,(sp n).2⟩
 have radial(q:V)(qC:q∈C₀):0<q 0:=by
   obtain ⟨x,hx,y,hy,rfl⟩:=exactC q qC
   have yr:0<y 0:=(Real.exp_pos _).trans_le ((coords y).mp hy).1.1
   simpa [c30rTod6TrueRindlerSpatialRecenter,endUnitAxis] using mul_pos (pos x hx) yr
 obtain ⟨mC,_,mCp,_,mCB⟩:=originalCompactPositiveNormalizedInterval C₀ cc ⟨z,kc₀ mid⟩ radial
 have dwindles:∀ᶠ n in atTop,wall n<ε*mC:=tends.eventually (Iio_mem_nhds (mul_pos he.1 mCp))
 obtain ⟨N,Nall⟩:=eventually_atTop.mp dwindles
 have inside(n:ℕ)(hn:N≤n):C₀⊆F.uncut n:=fun q hq=>covers n q (sameCap hq) (radial q hq) ((Nall n hn).trans_le (mul_le_mul_of_nonneg_left (mCB q hq).1 he.1.le))
 let b₀:=lo*Real.sqrt τ
 let low:=τ/hi^2
 let cost:=(max 1 hi)^2*a
 have bp:0<b₀:=mul_pos lp (Real.sqrt_pos.mpr tp)
 have lowp:0<low:=div_pos tp (sq_pos_of_pos hip)
 have cost0:0≤cost:=mul_nonneg (sq_nonneg _) a0
 have floors(v:ℝ)(hv:v∈Icc (0:ℝ) 1)(x:V)(hx:x∈K)(t:ℝ)(ht:|t|≤B):
    let z':=actualAxisRepack.symm (t,x)
    low≤graphActualClockSquare (G v) (axisRead 0) z' ∧ b₀^2≤ -G v z' 0 0 ∧ ∀j k,|G v z' j k|≤cost:=by
   intro z'
   let w:=actualAxisRepack.symm (t,endUnitAxis 0)
   have wZ:w∈Z:=originalCentralAxisIsInTheWholeMaterialRectangle B R Ang t Rp Ap ht
   obtain ⟨W,zw,_,gw⟩:=(geo x hx).1
   obtain ⟨tim,res⟩:=((geo x hx).2 v hv).1 w wZ
   obtain ⟨axis,price,values⟩:=c30rTod6_on_a_true_positive_buffered_radial_interval_all_original_heights_have_actual_time_and_inverse_time_floors_and_bounded_physical_coefficients_from_their_same_recentered_metric_values (X i) (c30rGlobalSharpTensor Q v) μ ν κ ε a₀ x t lo hi τ a lp (bounds x hx).1 (bounds x hx).2 tp a0 (((gw v hv).2.2 w (zw wZ)).1) tim.1 tim.2 res.gVal
   have b2:b₀^2=lo^2*τ:=by rw [show b₀=lo*Real.sqrt τ from rfl,mul_pow,Real.sq_sqrt tp.le]
   exact ⟨axis,b2.symm ▸ price,values⟩
 let O₄(n:ℕ):Opens E:=⟨(fun y:E=>(s n,y)) ⁻¹' F.space,
    F.openSpace.preimage (continuous_const.prodMk continuous_id)⟩
 have actual(n:ℕ)(hn:N≤n):
  let j:=actualGraphTiltedRepackImmersion (u n)
  let p:=actualGraphVerticalPhysicalSlope (u n)
  let N':=fun y=>stationaryGraphNormalCoord (G (s n)) p (j y)
  ∀x∈K,0<stationaryGraphPressure (G (s n)) p (j x) ∧ N' x=F.observer n x ∧
    chartB (G (s n)) (j x) (N' x) (N' x)= -1 ∧ chartB (G (s n)) (j x) (N' x) (eAxis 0)<0 ∧
    (∀w,chartB (G (s n)) (j x) (N' x) (fderiv ℝ j x w)=0) ∧
    -chartB (G (s n)) (j x) (N' x) (graphActualTemporalObserver (G (s n)) (axisRead 0) (j x))≤m ∧ actualGraphImmersionMaximalGauge (G (s n)) j N' x=0:=by
   intro j p N'
   let Vn:ℕ→Set V:=fun _=>F.uncut n
   have keep:C₀⊆⋃l,Vn l:=fun q hq=>mem_iUnion.mpr ⟨0,inside n hn hq⟩
   obtain ⟨k,used⟩:=prepare Vn (fun _=>F.openUncut n) (fun _ _ _=>Subset.rfl) keep
   exact used k le_rfl (s n) (sf n) (u n) (F.observer n) (O₄ n)
      (fun j k=>fixedTrueAnalyticFiber6 (s n) F.space (fun q:ℝ×E=>G q.1 q.2 j k) (F.smooth j k))
      (fun z hz=>⟨(F.det (s n,z) hz).ne,F.sym (s n,z) hz⟩)
      (fun x hx=>F.event n hx) (F.graphS n) (F.obsS n) (F.intrinsic n)
      (fun q hq=>heights n q (sameCap hq) (radial q hq) (inside n hn hq))
      (fun x hx=>lowp.trans_le (floors (s n) (sf n) x hx (u n x) (heights n x (sameCap (kc₀ hx)) (pos x hx) (inside n hn (kc₀ hx)))).1)
 let recd:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u:=
   {z:=z,R:=r,rp:=rp,first:=N,U:=F.space,openU:=F.openSpace,gS:=F.smooth,gN:=F.det,gSym:=F.sym,gLor:=F.lor,
    H:=B,hp:=Bnon,M:=m,mp:=zero_lt_one.trans_le mp,A:=cost,ap:=cost0,L:=low,lp:=lowp,b:=b₀,bp:=bp,
    regular:=fun n hn=>((F.graphS n).of_le (by simp)).mono (ball_subset_closedBall.trans (kc₀.trans (inside n hn))),
    height:=fun n hn x hx=>heights n x (sameCap (kc₀ (ball_subset_closedBall hx))) (pos x (ball_subset_closedBall hx)) (inside n hn (kc₀ (ball_subset_closedBall hx))),
    room:=by
      intro v hv x hx t ht
      have xs:x∈K:=ball_subset_closedBall hx
      exact ⟨inRoom v hv x xs t ht,floors v ⟨dp.trans hv.1,hv.2⟩ x xs t ht⟩,
    actual:=fun n hn x hx=>(actual n hn x (ball_subset_closedBall hx)).2.2}
 exact ⟨recd,rfl,rfl,rfl⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_original_finite_end_atlas_and_just_the_one_receding_family_of_geometric_maximal_fillings_produce_their_measured_full_annulus_including_its_clock_floor_and_all_buffered_normal_angles
