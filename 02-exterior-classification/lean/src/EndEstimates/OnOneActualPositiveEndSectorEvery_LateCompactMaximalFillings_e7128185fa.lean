import C30RTod6EveryActualCofinalFillingSequenceHasSmallOriginalLapseOnAllSufficientlyShortFixedSpheresAfterChoosingOneJointParameterAngleRoomBeforeTheFillings
import C30RTod6EveryTrueFixedSphereInOneSmallerOriginalAngularAndParameterSectorPassesForAllSufficientlyLateFillingsAtOnceFromItsOwnActualCofinalNormalLimits
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "P"=>(ℝ×Ω)
local notation "I₀"=>Icc (0:ℝ) 1
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}
attribute [local irreducible] graphActualClockSquare graphActualTemporalObserver stationaryGraphNormalCoord stationaryGraphPressure


/-- Every cofinal subfamily is made of the very same uncut solutions. -/
private def physicalFillingSubfamilyAtTheOriginalNumbers
 {G:ℝ→Cov2}{s:ℕ→ℝ}{u:ℕ→V→ℝ}(F:C30RTod6OriginalUncutPhysicalFillingGeometry G s u)
 (f:ℕ→ℕ):C30RTod6OriginalUncutPhysicalFillingGeometry G (s∘f) (u∘f) where
 space:=F.space
 openSpace:=F.openSpace
 smooth:=F.smooth
 det:=F.det
 sym:=F.sym
 lor:=F.lor
 uncut:=F.uncut∘f
 openUncut:=fun j=>F.openUncut (f j)
 observer:=F.observer∘f
 event:=fun j=>F.event (f j)
 graphS:=fun j=>F.graphS (f j)
 obsS:=fun j=>F.obsS (f j)
 intrinsic:=fun j=>F.intrinsic (f j)

/-- Reuse the measured fields, indices, full annulus and observers of the
original compact zeros; the native threshold is inherited from the
original number, not introduced as a second hypothesis. -/
private def physicalMeasuredSubfamilyAtTheActualIndices
 {G:ℝ→Cov2}{δ:ℝ}{s:ℕ→ℝ}{u:ℕ→V→ℝ}(a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u)
 (f:ℕ→ℕ)(later:∀n,n≤f n):C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ (s∘f) (u∘f) where
 z:=a.z
 R:=a.R
 rp:=a.rp
 first:=a.first
 U:=a.U
 openU:=a.openU
 gS:=a.gS
 gN:=a.gN
 gSym:=a.gSym
 gLor:=a.gLor
 H:=a.H
 hp:=a.hp
 M:=a.M
 mp:=a.mp
 A:=a.A
 ap:=a.ap
 L:=a.L
 lp:=a.lp
 b:=a.b
 bp:=a.bp
 regular:=fun j hj=>a.regular (f j) (hj.trans (later j))
 height:=fun j hj=>a.height (f j) (hj.trans (later j))
 room:=a.room
 actual:=fun j hj=>a.actual (f j) (hj.trans (later j))

/-- Pair the actual stationary field with an arbitrary original base unit
normal to the three actual meridian tangent columns at this supplied point.
Both time orientations are covered by the same absolute value. -/
def c30rTod6EveryOriginalBaseNormalOfThisActualFiniteMeridianHasSmallLapse
 (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(μ ν κ ε:ℝ)(y:Ω)(s:ℝ)(u:V→ℝ)(x:V)(η:ℝ):Prop:=
 let C:=fun p:P=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
 let q:P:=(ε*x 0,(y.1+ε*x 1,y.2+ε*x 2))
 let t:=fun p:P=>κ*u (C p)
 let g:=fun a:P=>actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime t a,c30rTod6ActualRegularAngularPoint (c30rTod6MovingTrueRindlerSpace t a))
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let z:=X (F (g q))
 let J:=(mfderiv NativeSpaceTimeModel STModel X (F (g q))).comp F
 ∀N:TVec z,c30rGlobalBaseTensor Qe s z N N= -1→(∀a:P,c30rGlobalBaseTensor Qe s z N (J (fderiv ℝ g q a))=0)→
  |-c30rGlobalBaseTensor Qe s z N (H.T z)|<η

/-- Every point, and every original unit normal, of this real parameter-
angle sector is small on all sufficiently late fillings at the single
fixed physical radius. The size of the sector and the choice of allowable
radii precede all graph/parameter sequences and all their samples. -/
theorem c30rTod6_the_original_receding_finite_end_meets_the_actual_small_base_lapse_bound_at_every_point_of_one_true_parameter_angle_sector_simultaneously_on_every_sufficiently_late_filling_at_any_fixed_sufficiently_short_physical_radius
 (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(Q:ℝ→Cov2)(raw:Opens E)
 (μ ν κ ε B τ M₀ cap dmax:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(ep:0<ε)(bn:0≤B)
 (tp:0<τ)(Mpos:1≤M₀)(cp:0<cap)(dp:0<dmax)(y:Ω)(O:Opens Ω)(yo:y∈O)
 (geom:c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry Q (fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) raw
   (c30rTod6ActualRegularAngularPoint (0,y)) μ ν)
 (orig:∀s∈I₀,EqOn (Q s) (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) (c30rTod6GenuineTwoOpenPositiveAxes raw))
 (xs:∀z∈c30rTod6GenuineTwoOpenPositiveAxes raw,ContMDiffAt NativeSpaceTimeModel STModel ∞ X z)
 (v₀:ℝ)(vi:v₀∈I₀)(fb ab:ℝ)(fp:0≤fb)(ap:0≤ab)(velocity:E→Ω)
 (joint:∀s∈I₀,∀z∈raw,∀i j:Ix4,ContDiffAt ℝ ∞ (fun a:ℝ×E=>Q a.1 a.2 i j) (s,z))
 (exterior:∀z∈c30rTod6GenuineTwoOpenPositiveAxes raw,X z∈H.outside)
 (factor:∀s∈I₀,∀z∈c30rTod6GenuineTwoOpenPositiveAxes raw,0<c30rGlobalL Qe s (X z) ∧ (c30rGlobalL Qe s (X z))^(1/3:ℝ)≤fb)
 (own:∀z,c30rTod6PhysicalNullRelabel μ ν z∈c30rTod6GenuineTwoOpenPositiveAxes raw→
    ContinuousAt velocity z ∧ ‖c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet (velocity z)‖≤ab ∧
    mfderiv STModel STModel X (c30rTod6PhysicalNullRelabel μ ν z)
      (c30rTod6PhysicalNullRelabel μ ν (c30rTod6TrueRegularBoostField κ (velocity z) z))=H.T (X (c30rTod6PhysicalNullRelabel μ ν z))):
 let K:=fun t=>actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (Q t)
 let G:=fun t=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe t) μ ν κ ε y
 let C:=fun p:P=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
 let U:Set P:=Ioo (0:ℝ) cap×ˢ(O:Set Ω)
 let z:=c30rTod6ActualRegularAngularPoint (0,y)
 let flight:=fun t (p:P)=>c30rTod6PhysicalNullRelabel μ ν (c30rTod5ActualRegularPositiveFiniteZoom κ ε y (actualAxisRepack.symm (t,C p)))
 (∀p∈U,∀t:ℝ,|t|≤B→flight t p∈c30rTod6GenuineTwoOpenPositiveAxes raw)→
 ∀η buffer:ℝ,0<η→0<buffer→∃b width:ℝ,0<b ∧ 0<width ∧ width<buffer ∧
 ∀(D:Opens V),MapsTo C U D→∀(δ:ℝ)(s:ℕ→ℝ)(u:ℕ→V→ℝ)
 (F:C30RTod6OriginalUncutPhysicalFillingGeometry G s u)(a:ℕ→C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u),
 0≤δ→(∀n,s n∈Icc δ 1)→(⋃j:ℕ,ball (a j).z (a j).R)=(D:Set V)→(∀j,(a j).H=B)→
 (∀T:Set V,IsCompact T→T⊆D→∀ᶠ n in atTop,T⊆F.uncut n)→
 (∀x∈D,(∀ᶠ n in atTop,let event:=actualGraphTiltedRepackImmersion (u n) x
   let pp:=actualGraphVerticalPhysicalSlope (u n)
   τ/(x 0)^2≤graphActualClockSquare (G (s n)) (axisRead 0) event ∧
   -chartB (G (s n)) event (stationaryGraphNormalCoord (G (s n)) pp event) (graphActualTemporalObserver (G (s n)) (axisRead 0) event)≤M₀) ∧
   ∀s₀∈Icc δ 1,∀t:ℝ,|t|≤B→let event:=actualAxisRepack.symm (t,endUnitAxis 0)
    let Gc:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe s₀) μ ν κ (ε*x 0) (y+ε • (x 1,x 2))
    IsUnit (Gc event).det ∧ (Gc event).transpose=Gc event ∧
    (∃L:E≃L[ℝ]E,∀v w, chartB Gc event v w=graphMinkowskiPair (L v) (L w)) ∧ Gc event 0 0≤ -τ)→
 ∀rad∈Ioc (0:ℝ) width,∀ᶠ j in atTop,∀x:V,
  (s j,(y.1+ε*x 1,y.2+ε*x 2))∈closedBall (v₀,y) b→ε*x 0=rad→
  c30rTod6EveryOriginalBaseNormalOfThisActualFiniteMeridianHasSmallLapse Qe X μ ν κ ε y (s j) (u j) x η:=by
 intro K G C U z flight patch η buffer ηp buf
 obtain ⟨W,A,small,r,b,tile,Rcut,α,cost,oy,sub,rp,rc,bp,bd,ad,tileP,cutP,cutLe,αp,cn,room,G₀,U₀,ac,az,abst,af,ag,asp,solve⟩:=
    c30rTod6_before_any_actual_filling_is_chosen_one_original_parameter_and_material_angle_sector_has_a_common_small_physical_base_lapse_for_all_its_own_trapped_meridians_at_every_sufficiently_short_fixed_radius
      Qe X Q raw μ ν κ ε B τ M₀ cap dmax mp np kp ep bn tp Mpos cp dp y O yo geom orig xs v₀ vi fb ab fp ap velocity joint exterior factor own patch
 obtain ⟨area,width,central,wpos,wle,price⟩:=solve η (min buffer cap) ηp (lt_min buf cp)
 obtain ⟨a,apos,_inside,uniform⟩:=
    c30rTod6_one_smaller_original_parameter_and_angular_window_on_a_fixed_physical_sphere_passes_together_for_all_late_fillings_as_soon_as_each_true_cofinal_sequence_has_its_own_physical_limit
      ε ep y v₀ cap O yo area central
 refine ⟨a,width,apos,wpos,wle.trans_le (min_le_left _ _),?_⟩
 intro D maps δ s u F tiles δp inside cover heights exhaust measured rad rd
 let ok:=fun j x=>c30rTod6EveryOriginalBaseNormalOfThisActualFiniteMeridianHasSmallLapse Qe X μ ν κ ε y (s j) (u j) x η
 apply uniform D s rad ⟨rd.1,rd.2.trans_lt (wle.trans_le (min_le_right _ _))⟩ maps ok
 intro f later
 let A':=fun j:ℕ=>physicalMeasuredSubfamilyAtTheActualIndices (tiles j) f later
 let F':=physicalFillingSubfamilyAtTheOriginalNumbers F f
 have tend:Tendsto f atTop atTop:=tendsto_atTop.mpr (fun b'=>(eventually_ge_atTop b').mono (fun n h=>h.trans (later n)))
 have exhaust':∀T:Set V,IsCompact T→T⊆D→∀ᶠ j in atTop,T⊆F'.uncut j:=fun T tc td=>tend.eventually (exhaust T tc td)
 obtain ⟨d,s₀,h,e,dm,_sd,sc,_es,_hs,_first,_law,obs⟩:=
   price D maps δ (s∘f) (u∘f) F' A' δp (fun j=>inside (f j)) cover heights exhaust'
     (fun x hx=>⟨tend.eventually (measured x hx).1,(measured x hx).2⟩)
 refine ⟨d,s₀,dm,sc,?_⟩;intro T tc td v vt
 obtain ⟨l,p,lm,pk,moving,along⟩:=obs T tc td v vt
 refine ⟨l,p,lm,pk,moving,?_⟩;intro chosen fixed
 exact along rad rd fixed chosen
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_receding_finite_end_meets_the_actual_small_base_lapse_bound_at_every_point_of_one_true_parameter_angle_sector_simultaneously_on_every_sufficiently_late_filling_at_any_fixed_sufficiently_short_physical_radius
