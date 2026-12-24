import C30RTod6TheSameRealPositiveHalfLimitPaysItsWholeRegularGradientAndPressureOnAllApproachingRadiiFromTheActualEndWideTimeAnglesOfItsOwnRecedingCompactSolutions
import C30RTod6EveryRegularPositivePointOfTheRealFillingLimitReceivesItsOwnZeroMeanCurvatureFromTheMeasuredPuncturedAnnuliOnTheOriginalTiltedChartWithoutASuppliedSpacelikeSolution
import C30RTod6BeforeAnyLimitIsSelectedTheSameActualPositiveEndAdmitsUniformSignedMetricAndTimePricesThroughoutEveryTrappedPhysicalHalfGraphAndAllItsClosedParameters
import C30RTod6TheOneChosenClosedPhysicalRimBookOfTheRecedingCompactSolutionsKeepsItsEntireSignedHalfBallInsideTheirGenuineHyperbolicInverseDomainBeforeAnyLimit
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

private theorem trueNullRulersOnEveryStrictlyTrappedRegularHalfGraph
 (μ ν a:ℝ)(mp:0<μ)(np:0<ν)(x:V)(h:|a|<x 0):
 let z:=actualAxisRepack.symm (a,x)
 0<c30rTod6PhysicalNullRelabel μ ν z 0 ∧ 0<c30rTod6PhysicalNullRelabel μ ν z 1:=by
 intro z
 obtain ⟨t,l⟩:=c30rLead14_actualAxisRepack_symm_reads_all_slots (a,x)
 have z0:z 0=a:=t
 have z1:z 1=x 0:=l 0
 have ap:0<a+x 0:=by linarith only [(abs_lt.mp h).1]
 have am:0<x 0-a:=sub_pos.mpr (abs_lt.mp h).2
 have eq0:c30rTod6PhysicalNullRelabel μ ν z 0=(a+x 0)*μ:=by
   simp [c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,axisRead,eAxis,z0,z1]
 have eq1:c30rTod6PhysicalNullRelabel μ ν z 1=(x 0-a)*ν:=by
   simp [c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,axisRead,eAxis,z0,z1]
 rw [eq0,eq1];exact ⟨mul_pos ap mp,mul_pos am np⟩

/-- The measured compact filling roots on a true positive end determine one
regular odd half of the original physical book.  The room, its cut radius and
its coefficient prices are fixed before the graph sequence and its parameter
limit.  The punctured equation, regular slope, pressure, inverse cone coordinate,
and zero seam value all come from those same roots. -/
theorem c30rTod6_the_same_measured_actual_receding_compact_graphs_produce_their_own_signed_regular_half_limit_on_one_preselected_physical_end_room
 (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(Q:ℝ→Cov2)(raw:Opens E)
 (μ ν κ ε B τ M₀ cap dmax:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(ep:0<ε)(bn:0≤B)
 (tp:0<τ)(Mpos:1≤M₀)(cp:0<cap)(dp:0<dmax)(y:Ω)(O:Opens Ω)(yo:y∈O)
 (geom:c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry Q (fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) raw
   (c30rTod6ActualRegularAngularPoint (0,y)) μ ν)
 (orig:∀s∈I₀,EqOn (Q s) (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) (c30rTod6GenuineTwoOpenPositiveAxes raw))
 (xs:∀z∈c30rTod6GenuineTwoOpenPositiveAxes raw,ContMDiffAt NativeSpaceTimeModel STModel ∞ X z)
 (v₀:ℝ)(vi:v₀∈I₀)(tb fb gb ab:ℝ)(tp':0≤tb)(fp:0≤fb)(gp:0≤gb)(ap:0≤ab):
 let K:=fun t=>actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (Q t)
 let G:=fun t=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe t) μ ν κ ε y
 let C:=fun p:P=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
 let U:Set P:=Ioo (0:ℝ) cap×ˢ(O:Set Ω)
 let z:=c30rTod6ActualRegularAngularPoint (0,y)
 let flight:=fun t (p:P)=>c30rTod6PhysicalNullRelabel μ ν (c30rTod5ActualRegularPositiveFiniteZoom κ ε y (actualAxisRepack.symm (t,C p)))
 (∀p∈U,∀t:ℝ,|t|≤B→flight t p∈c30rTod6GenuineTwoOpenPositiveAxes raw)→
 ∃(W:Opens E)(A:C30RTod6OneClosedPhysicalRimRoom)(small:Opens Ω)(r b:ℝ),
 y∈small ∧ (small:Set Ω)⊆O ∧ 0<r ∧ r<cap ∧ 0<b ∧ b<dmax ∧ A.d<b ∧
 c30rTod6MeasuredClosedPhysicalChart Q (fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) μ ν raw W ∧
 A.G=K ∧ A.U=I₀×ˢ(W:Set E) ∧ A.c=v₀ ∧ A.z=z ∧ A.boost=tb ∧ A.factor=fb ∧ A.gravity=gb ∧ A.spin=ab ∧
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
 ∃(d:ℕ→ℕ)(s₀:ℝ)(h:V→ℝ)(ρ w:P→ℝ)(e:A.RealHalf),
 StrictMono d ∧ s₀∈Icc δ 1 ∧ Tendsto (fun n=>s (d n)) atTop (𝓝 s₀) ∧ ContDiffOn ℝ ∞ h D ∧
 (∀x∈D,Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) x) atTop (𝓝 (actualGraphFullJetDisplay h x))) ∧
 (∀x∈D,c30rTod6SameFinitePhysicalMaximalEquation G s₀ h x) ∧
 (∀(T:Set V),IsCompact T→T⊆D→∀(q:ℕ→V),(∀n,q n∈T)→∃(d':ℕ→ℕ)(p:V),StrictMono d' ∧ p∈T ∧ Tendsto (fun n=>q (d' n)) atTop (𝓝 p) ∧
   Tendsto (fun n=>actualAxisRepack.symm (u (d (d' n)) (q (d' n)),q (d' n))) atTop (𝓝 (actualAxisRepack.symm (h p,p))) ∧
   ∀i:Ix3,Tendsto (fun n=>actualGraphVerticalPhysicalSlope (u (d (d' n))) (actualAxisRepack.symm (u (d (d' n)) (q (d' n)),q (d' n))) i) atTop (𝓝 (actualGraphVerticalPhysicalSlope h (actualAxisRepack.symm (h p,p)) i))) ∧
 let t:=fun p:P=>κ*h (C p)
 let Up:Set P:=Ioo (0:ℝ) (r/2)×ˢ(small:Set Ω)
 let Vr:Set P:=Ioo (0:ℝ) r×ˢ(small:Set Ω)
 let R:=fun q:P=>(q.1*Real.cosh (t q),q.2)
 let Y:=c30rTod6ActualRegularAngularPoint
 e.s=s₀ ∧ ContDiffOn ℝ ∞ ρ Up ∧ ContDiffOn ℝ ∞ w Up ∧
 (∀p∈Up,(ρ p,p.2)∈Vr ∧ ρ p*Real.cosh (t (ρ p,p.2))=p.1 ∧ w p=ρ p*Real.sinh (t (ρ p,p.2))) ∧
 EqOn e.b (w∘c30rTod6TrueRegularSpatialFoot) (ball z b∩actualGraphFaceHalf) ∧ (∀x:V,x 0=0→e.b x=0) ∧
 ∀p∈Vr,Y (R p)∈ball z b∩actualGraphFaceHalf→
 (fun q:P=>e.b (Y (R q)))=ᶠ[𝓝 p](fun q:P=>q.1*Real.sinh (t q)) ∧ 0<deriv (fun l:ℝ=>l*Real.cosh (t (l,p.2))) p.1:=by
 intro K G C U z flight patch
 have z0:z 0=0:=by simp [z,c30rTod6ActualRegularAngularPoint,endUnitAxis]
 obtain ⟨W₀,A₀,b₀,r₀,_,pre,an,bp,rp₀,cocoon⟩:=
   c30rTod6_the_actual_signed_finite_end_supplies_one_uniform_coefficient_and_future_time_price_for_all_its_trapped_graphs_before_any_limit_is_chosen
     Q (fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) raw z z0 μ ν geom
 let c:ℝ:=(2*Real.exp (κ*B)/κ)/Real.sqrt τ
 have cpos:0<c:=by dsimp [c];positivity
 have mp₀:0<M₀:=lt_of_lt_of_le zero_lt_one Mpos
 let m:ℝ:=(2*M₀*c)⁻¹^2
 have pm:0<m:=by dsimp [m];positivity
 let L:NNReal:=⟨3*(M₀*(Real.sqrt (A₀+c^2)+c)/b₀),by positivity⟩
 let width:=min dmax r₀
 have widthPos:0<width:=lt_min dp rp₀
 obtain ⟨W,A,O₁,r,b,yo',small,rp,rc,bp',bd,ad,room,ag,au,ac,az,abst,abfa,abgr,absp,foot,build⟩:=
   c30rTod6_one_angularly_fixed_true_end_chamber_for_all_receding_maximal_zeros_keeps_the_entire_physical_half_ball_inside_its_own_regular_inverse_chart
     X (fun s=>c30rGlobalSharpTensor Qe s) Q raw y O yo μ ν κ ε B kp ep bn geom orig width cap m widthPos cp pm L v₀ vi tb fb gb ab tp' fp gp ap patch
 refine ⟨W,A,O₁,r,b,yo',small,rp,rc,bp',bd.trans_le (min_le_left ..),ad,room,ag,au,ac,az,abst,abfa,abgr,absp,?_⟩
 intro D maps δ s u F a δp sd cov ah exhaust paid
 obtain ⟨d,s₀,h,dm,is₀,sc,hs,jets,law,moving⟩:=
   c30rTod6_the_original_receding_finite_maximal_fillings_and_their_true_time_angles_alone_determine_the_smooth_punctured_comparison_at_one_parameter_on_all_moving_cuts
    G δ s sd u a D cov
 have full(n:ℕ):s n∈I₀:=⟨δp.trans (sd n).1,(sd n).2⟩
 have hf:s₀∈I₀:=⟨δp.trans is₀.1,is₀.2⟩
 let t:=fun p:P=>κ*h (C p)
 let Vr:Set P:=Ioo (0:ℝ) r×ˢ(O₁:Set Ω)
 let Up:Set P:=Ioo (0:ℝ) (r/2)×ˢ(O₁:Set Ω)
 let Db:Set V:=ball z b∩actualGraphFaceHalf
 have inc:Vr⊆U:=fun _ hp=>⟨⟨hp.1.1,hp.1.2.trans rc⟩,small hp.2⟩
 obtain ⟨ρ,w,rS,wS,inv,make⟩:=build D maps s u F δ a full cov ah exhaust d s₀ h dm sc hf hs jets
 let v:=w∘c30rTod6TrueRegularSpatialFoot
 let jr:=actualGraphTiltedRepackImmersion v
 have cards(x:V)(hx:x∈D):∃a':C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u,x∈ball a'.z (2*a'.R) ∧ a'.H=B:=by
   have mbr:x∈⋃j:ℕ,ball (a j).z (a j).R:=cov.symm ▸ hx
   obtain ⟨j,hj⟩:=mem_iUnion.mp mbr
   exact ⟨a j,ball_subset_ball (by linarith only [(a j).rp]) hj,ah j⟩
 have inv3(p:P)(hp:p∈Up):(ρ p,p.2)∈Vr ∧ ρ p*Real.cosh (t (ρ p,p.2))=p.1 ∧ w p=ρ p*Real.sinh (t (ρ p,p.2)):=by
   have fixed:=inv p hp
   exact ⟨fixed.1,fixed.2.1,fixed.2.2.1⟩
 let kc:=1-Real.exp (-2*(κ*B))
 have klt:kc<1:=sub_lt_self _ (Real.exp_pos _)
 have trap(x:V)(hx:x∈Db):|v x|<x 0:=by
   have fx:=foot hx
   have low:0<x 0:=fx.1.1
   have bnd:|v x|≤kc*(x 0):=(inv _ fx).2.2.2.1
   exact bnd.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right klt low)
 have read(x:V)(hx:x∈Db):jr x∈W₀ ∧ b₀^2≤ -(K s₀ (jr x) 0 0) ∧ ∀i:Ix4,|K s₀ (jr x) i i|≤A₀:=by
   have hr:x∈ball z r₀:=ball_subset_ball (bd.le.trans (min_le_right ..)) hx.1
   have low:0<x 0:=(foot hx).1.1
   obtain ⟨inside,p⟩:=cocoon x hr (v x) (by rw [abs_of_pos low];exact (trap x hx).le)
   exact ⟨inside,p s₀ hf⟩
 let LL:=c30rTod6TrueNormalizedPositiveMeridianLinear ε
 have cs:ContDiff ℝ ∞ C:=LL.contDiff.comp (contDiff_id.sub contDiff_const)
 have tS:ContDiffOn ℝ ∞ t Vr:=contDiffOn_const.mul (hs.comp cs.contDiffOn (fun _ h=>maps (inc h)))
 have estimate(x:V)(hx:x∈Db):‖fderiv ℝ v x‖≤(L:ℝ) ∧ m≤stationaryGraphPressure (K s₀) (actualGraphVerticalPhysicalSlope v) (jr x):=by
   have rx:=read x hx
   have zi:=pre.1 rx.1
   obtain ⟨aa,bb⟩:=trueNullRulersOnEveryStrictlyTrappedRegularHalfGraph μ ν (v x) mp np x (trap x hx)
   have zr:c30rTod6PhysicalNullRelabel μ ν (jr x)∈c30rTod6GenuineTwoOpenPositiveAxes raw:=⟨zi,aa,bb⟩
   have gg:=(pre.2.2 s₀ hf).2 (jr x) rx.1
   refine c30rTod6_the_true_spatial_regraph_of_the_punctured_limit_gets_one_uniform_regular_slope_and_pressure_from_its_actual_filling_normals_even_as_the_physical_radius_goes_to_zero
     Qe X (Q s₀) μ ν κ ε δ r B τ M₀ A₀ b₀ kp ep tp an bp y O₁ s sd u d dm.tendsto_atTop s₀ is₀ sc h ρ w
       tS wS (fun p hp=>⟨(inv3 p hp).1,(inv3 p hp).2.1,(inv3 p hp).2.2,(inv p hp).2.2.2.2⟩) ?_ x (foot hx) (xs _ zr) (orig s₀ hf zr) (isUnit_iff_ne_zero.mpr (ne_of_lt gg.1)) gg.2.2.2.1 rx.2.1 rx.2.2
   intro p hp
   have xd:=maps (inc hp)
   exact ⟨(hs.contDiffAt (D.isOpen.mem_nhds xd)).differentiableAt (by simp),cards _ xd,jets _ xd,(paid _ xd).1,(paid _ xd).2 s₀ is₀⟩
 have equation(x:V)(hx:x∈Db):=(c30rTod6_every_true_positive_regular_point_of_the_same_measured_maximal_limit_satisfies_the_original_geometric_equation_from_its_actual_compact_filling_equations
     Qe X Q raw W₀ κ μ ν ε δ r B kp ep y O₁ D s sd u d dm.tendsto_atTop s₀ is₀ hf sc h ρ w pre (orig _ hf) (fun _ h=>maps (inc h)) hs
      (fun p hp=>patch p (inc hp)) cards jets law rS wS inv3 x (foot hx) (read x hx).1)
 obtain ⟨e,es,eb,ez,ec⟩:=make estimate (fun x hx=>⟨(equation x hx).2.2.1,(equation x hx).2.2.2⟩)
 exact ⟨d,s₀,h,ρ,w,e,dm,is₀,sc,hs,jets,law,moving,es,rS,wS,inv3,eb,ez,ec⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_measured_actual_receding_compact_graphs_produce_their_own_signed_regular_half_limit_on_one_preselected_physical_end_room
