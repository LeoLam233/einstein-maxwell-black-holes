import C30RTod6AllPointsOfOneTrulyFixedAngularAndParameterSectorHaveSmallLapseForEveryLateCompactFillingInTheTrueStationaryHandOfThatVeryOriginalEnd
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

private theorem trueNullRulersOnTheCompactPhysicalCutHU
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

private theorem onePriceOnTheSameClosedRimForThePhysicalCutHU
 (Q:ActualNormalizedErnstPotentials H)(A:C30RTod6OneClosedPhysicalRimRoom):
 ∃r>0,∃R>0,R≤A.d/2 ∧ ∃α C:ℝ,0<α ∧ 0≤C ∧
 ∀(a:C30RTod6ActualFiniteRimJetExtraction Q)(ρ:ℝ),0≤ρ→A.Reads a r R ρ→
 |c30rTod6OriginalRimObserverLapse Q a.last|≤C*ρ^α:=by
 classical
 obtain ⟨r,rp,R,Rp,all⟩:=c30rTod6_the_entire_closed_physical_deformation_interval_controls_the_lapse_of_each_original_receding_observer_near_its_own_true_small_sphere_even_at_both_parameter_endpoints
   (I:=A.RealHalf) Q A.G A.U A.openU A.smooth A.det A.sym A.lor A.c A.cc A.z A.seam A.here A.time A.d A.m A.slope A.radpos A.pressure A.L
   A.boost A.factor A.gravity A.spin A.boostnon A.factornon A.gravnon A.spinnon
 let R':=min R (A.d/2)
 have leR:R'≤R:=min_le_left _ _
 refine ⟨r,rp,R',lt_min Rp (half_pos A.radpos),min_le_right _ _,?_⟩
 by_cases filled:∃e:A.RealHalf,e.s∈(closedBall A.c r∩Icc (0:ℝ) 1)
 · obtain ⟨e₀,e0⟩:=filled
   let f:A.RealHalf→A.RealHalf:=fun e=>if e.s∈(closedBall A.c r∩Icc (0:ℝ) 1) then e else e₀
   have inside(e:A.RealHalf):(f e).s∈(closedBall A.c r∩Icc (0:ℝ) 1):=by
      by_cases he:e.s∈(closedBall A.c r∩Icc (0:ℝ) 1)
      · simpa only [f,if_pos he] using he
      · simpa only [f,if_neg he] using e0
   obtain ⟨α,C,ap,_,cp,paid⟩:=all f inside
   refine ⟨α,C,ap,cp,?_⟩
   rintro a ρ non ⟨e,he,⟨cut⟩⟩
   have same:f e=e:=if_pos he
   have wider:C30RTod6ComparisonObserverOnItsActualPositiveHalf e a ρ R A.boost A.factor A.gravity A.spin:=
     {cut with here:=ball_subset_ball leR cut.here,foot:=ball_subset_ball leR cut.foot}
   exact paid e a ρ non (same.symm ▸ wider)
 · refine ⟨1,0,zero_lt_one,le_rfl,?_⟩
   rintro a ρ _ ⟨e,he,_⟩
   exact (filled ⟨e,he⟩).elim

/-- A physical tolerance fixes, before any compact filling is selected, a
joint open parameter-and-angle sector and all sufficiently short strictly
positive radii. On every fixed such radius the actual filling normals
obey this tolerance wherever their limiting parameter and material angle
belong to that sector. Both the filling height bound and the actual full
first-jet convergence are retained, so the cut belongs to this very
filling sequence and no independently registered limiting graph is used. -/
theorem c30rTod6_the_original_closed_parameter_rim_uses_its_signed_metric_for_reflection_and_its_actual_positive_family_for_every_true_normal_observation_in_both_stationary_hands
 (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(Q gActual:ℝ→Cov2)(raw:Opens E)
 (μ ν κ ε B τ M₀ cap dmax:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(ep:0<ε)(bn:0≤B)
 (tp:0<τ)(Mpos:1≤M₀)(cp:0<cap)(dp:0<dmax)(y:Ω)(O:Opens Ω)(yo:y∈O)
 (geom:c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry Q (fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) raw
   (c30rTod6ActualRegularAngularPoint (0,y)) μ ν)
 (orig:∀s∈I₀,EqOn (Q s) (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) (c30rTod6GenuineTwoOpenPositiveAxes raw))
 (sameActual:∀s∈I₀,EqOn (gActual s) (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) (c30rTod6GenuineTwoOpenPositiveAxes raw))
 (xs:∀z∈c30rTod6GenuineTwoOpenPositiveAxes raw,ContMDiffAt NativeSpaceTimeModel STModel ∞ X z)
 (v₀:ℝ)(vi:v₀∈I₀)(fb ab:ℝ)(fp:0≤fb)(ap:0≤ab)(velocity:E→Ω)
 (joint:∀s∈I₀,∀z∈raw,∀i j:Ix4,ContDiffAt ℝ ∞ (fun a:ℝ×E=>gActual a.1 a.2 i j) (s,z))
 (exterior:∀z∈c30rTod6GenuineTwoOpenPositiveAxes raw,X z∈H.outside)
 (factor:∀s∈I₀,∀z∈c30rTod6GenuineTwoOpenPositiveAxes raw,0<c30rGlobalL Qe s (X z) ∧ (c30rGlobalL Qe s (X z))^(1/3:ℝ)≤fb)
 (σ:ℝ)(squ:σ^2=1)
 (own:∀z,c30rTod6PhysicalNullRelabel μ ν z∈c30rTod6GenuineTwoOpenPositiveAxes raw→
    ContinuousAt velocity z ∧ ‖c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet (velocity z)‖≤ab ∧
    mfderiv STModel STModel X (c30rTod6PhysicalNullRelabel μ ν z)
      (c30rTod6PhysicalNullRelabel μ ν (c30rTod6TrueRegularBoostField (σ*κ) (velocity z) z))=H.T (X (c30rTod6PhysicalNullRelabel μ ν z))):
 let K:=fun t=>actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (Q t)
 let G:=fun t=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe t) μ ν κ ε y
 let C:=fun p:P=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
 let U:Set P:=Ioo (0:ℝ) cap×ˢ(O:Set Ω)
 let z:=c30rTod6ActualRegularAngularPoint (0,y)
 let flight:=fun t (p:P)=>c30rTod6PhysicalNullRelabel μ ν (c30rTod5ActualRegularPositiveFiniteZoom κ ε y (actualAxisRepack.symm (t,C p)))
 (∀p∈U,∀t:ℝ,|t|≤B→flight t p∈c30rTod6GenuineTwoOpenPositiveAxes raw)→
 ∃(W:Opens E)(A:C30RTod6OneClosedPhysicalRimRoom)(small:Opens Ω)(r b tile Rcut α cost:ℝ),
 y∈small ∧ (small:Set Ω)⊆O ∧ 0<r ∧ r<cap ∧ 0<b ∧ b<dmax ∧ A.d<b ∧
 0<tile ∧ 0<Rcut ∧ Rcut≤A.d/2 ∧ 0<α ∧ 0≤cost ∧
 c30rTod6MeasuredClosedPhysicalChart Q (fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) μ ν raw W ∧
 A.G=K ∧ A.U=I₀×ˢ(W:Set E) ∧ A.c=v₀ ∧ A.z=z ∧ A.boost=B ∧ A.factor=fb ∧ A.gravity=|κ| ∧ A.spin=ab ∧
 ∀η buffer:ℝ,0<η→0<buffer→∃(area:Opens (ℝ×Ω))(width:ℝ),(v₀,y)∈area ∧ 0<width ∧ width<buffer ∧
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

 ∃(d:ℕ→ℕ)(s₀:ℝ)(h:V→ℝ)(e:A.RealHalf),StrictMono d ∧ s₀∈Icc δ 1 ∧ Tendsto (fun n=>s (d n)) atTop (𝓝 s₀) ∧
   e.s=s₀ ∧ ContDiffOn ℝ ∞ h D ∧ (∀x∈D,|h x|≤B ∧ Tendsto (fun j=>actualGraphFullJetDisplay (u (d j)) x) atTop (𝓝 (actualGraphFullJetDisplay h x))) ∧ (∀x∈D,c30rTod6SameFinitePhysicalMaximalEquation G s₀ h x) ∧
 ∀(T:Set V),IsCompact T→T⊆D→∀(x:ℕ→V),(∀n,x n∈T)→
 ∃(l:ℕ→ℕ)(p:V),StrictMono l ∧ p∈T ∧ Tendsto (fun j=>x (l j)) atTop (𝓝 p) ∧
 ∀rad∈Ioc (0:ℝ) width,(∀j,ε*(x j) 0=rad)→
 let J:=fun w:V=>(ε*w 0,(y.1+ε*w 1,y.2+ε*w 2))
 let tN:=fun j (q:P)=>κ*u (d (l j)) (C q)
 let t:=fun q:P=>κ*h (C q)
 let rP:=c30rTod6MovingTrueRindlerSpace t (J p)
 let Y:=c30rTod6ActualRegularAngularPoint
 (s₀,(J p).2)∈area→
 let Yj:=fun (j:ℕ)(q:P)=>actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime (tN j) q,Y (c30rTod6MovingTrueRindlerSpace (tN j) q))
 let FF:=c30rTod6PhysicalNullRelabel μ ν
 let xj:=fun j=>X (FF (Yj j (J (x (l j)))))
 let Xj:=fun j=>(mfderiv NativeSpaceTimeModel STModel X (FF (Yj j (J (x (l j)))))).comp FF
 ∀ᶠ j in atTop,∀N:TVec (xj j),c30rGlobalBaseTensor Qe (s (d (l j))) (xj j) N N= -1 →
  (∀v:P,c30rGlobalBaseTensor Qe (s (d (l j))) (xj j) N (Xj j (fderiv ℝ (Yj j) (J (x (l j))) v))=0)→
  |-c30rGlobalBaseTensor Qe (s (d (l j))) (xj j) N (H.T (xj j))|<η:=by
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
     X (fun s=>c30rGlobalSharpTensor Qe s) Q raw y O yo μ ν κ ε B kp ep bn geom orig width cap m widthPos cp pm L v₀ vi B fb |κ| ab bn fp (abs_nonneg κ) ap patch
 obtain ⟨tile,tilePos,Rcut,cutPos,subCut,α,cost,αpos,costNon,price⟩:=onePriceOnTheSameClosedRimForThePhysicalCutHU Qe A
 refine ⟨W,A,O₁,r,b,tile,Rcut,α,cost,yo',small,rp,rc,bp',bd.trans_le (min_le_left ..),ad,tilePos,cutPos,subCut,αpos,costNon,room,ag,au,ac,az,abst,abfa,abgr,absp,?_⟩
 intro η buffer ηpos bufpos
 obtain ⟨area,cut,atCenter,cutP,cutB,place⟩:=
   c30rTod6_one_original_parameter_angle_neighbourhood_fits_every_true_bounded_boost_meridian_its_foot_and_its_measured_lapse_reserve_on_all_sufficiently_small_positive_spheres
     A κ B bn y O₁ yo' az r tile Rcut α cost η buffer rp tilePos cutPos αpos ηpos bufpos
 have atTrueCenter:(v₀,y)∈area:=by simpa only [ac] using atCenter
 refine ⟨area,cut,atTrueCenter,cutP,cutB,?_⟩
 intro D maps δ s u F a δp sd cov ah exhaust paid
 obtain ⟨d,s₀,h,dm,is₀,sc,hs,jets,law,observe⟩:=
   c30rTod6_the_same_receding_physical_three_tangents_give_every_original_unit_normal_its_fixed_positive_radius_lapse_in_both_true_stationary_time_orientations
    Qe G δ δp s sd u a D cov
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
   obtain ⟨aa,bb⟩:=trueNullRulersOnTheCompactPhysicalCutHU μ ν (v x) mp np x (trap x hx)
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

 have bounded(q:V)(qd:q∈D):|h q|≤B:=by
   obtain ⟨card,here,capEq⟩:=cards q qd
   have evalTime:Continuous (fun j:ActualGraphFullJet=>j.2.1):=continuous_fst.comp continuous_snd
   have seq:Tendsto (fun j=>u (d j) q) atTop (𝓝 (h q)):=evalTime.continuousAt.tendsto.comp (jets q qd)
   apply le_of_tendsto seq.abs
   filter_upwards [dm.tendsto_atTop.eventually_ge_atTop card.first] with j hj
   exact (card.height _ hj _ here).trans_eq capEq
 refine ⟨d,s₀,h,e,dm,is₀,sc,es,hs,fun q qd=>⟨bounded q qd,jets q qd⟩,law,?_⟩
 intro T tc td x xt
 obtain ⟨l,p,lm,pk,xconv,measure⟩:=observe T tc td x xt
 refine ⟨l,p,lm,pk,xconv,?_⟩
 intro rad radBound fixed J tN tLast rP Y inSector Yj FF xj Xj
 have radpos:0<rad:=radBound.1
 have pRad:(J p).1=rad:=by
   have c:Continuous (fun v:V=>v 0):=(EuclideanSpace.proj 0:V→L[ℝ]ℝ).continuous
   have a:Tendsto (fun j=>ε*(x (l j)) 0) atTop (𝓝 (ε*p 0)):=tendsto_const_nhds.mul (c.continuousAt.tendsto.comp xconv)
   have b':Tendsto (fun j=>ε*(x (l j)) 0) atTop (𝓝 rad):=tendsto_const_nhds.congr (fun j=>(fixed (l j)).symm)
   exact tendsto_nhds_unique a b'
 obtain ⟨original,tileMem,ηreserve,uniform⟩:=place s₀ (J p).2 inSector rad radBound
 have inRoom:J p∈Vr:=by
   change (J p).1∈Ioo (0:ℝ) r ∧ (J p).2∈O₁
   exact ⟨pRad.symm ▸ original.1,original.2⟩
 have heightB:|h (C (J p))|≤B:=bounded _ (maps (inc inRoom))
 have sameEvent:Y rP=Y (rad*Real.cosh (κ*h (C (J p))),(J p).2):=by
   change Y ((J p).1*Real.cosh (κ*h (C (J p))),(J p).2)=_
   rw [pRad]
 have actualPlacement:Y rP∈ball A.z Rcut ∧ c30rTod6TheFootInTheActualFiniteGraphRoom (Y rP)∈ball A.z Rcut ∧ (Y rP) 0≤1:=by
   rw [sameEvent]; exact uniform _ heightB
 obtain ⟨within,footMem,axisSmall⟩:=actualPlacement
 have band:Y rP∈ball z b:=by
   have fixedCenter:A.z=z:=az
   have here:Y rP∈ball A.z b:=ball_subset_ball ((subCut.trans (half_le_self A.radpos.le)).trans ad.le) within
   exact fixedCenter ▸ here
 have posP:0<(J p).1:=inRoom.1.1
 have posR:0<(Y rP) 0:=by
   change 0<c30rTod6ActualRegularAngularPoint (c30rTod6MovingTrueRindlerSpace tLast (J p)) 0
   simpa [c30rTod6ActualRegularAngularPoint,c30rTod6MovingTrueRindlerSpace,endUnitAxis] using (mul_pos posP (Real.cosh_pos (tLast (J p))))
 have halfMem:Y rP∈Db:=⟨band,posR⟩
 obtain ⟨germ,der⟩:=ec (J p) inRoom halfMem
 let reg:=fun q:P=>e.b (Y q)
 let event:=actualAxisRepack.symm (reg rP,Y rP)
 have inChart:Y rP∈ball A.z A.d:=ball_subset_ball (subCut.trans (half_le_self A.radpos.le)) within
 have ev:=e.event (Y rP) inChart
 have ev':(e.s,actualGraphFaceJetSpacetime (actualGraphOddJet e.b (Y rP)))∈I₀×ˢ(W:Set E):=(congrArg (fun U:Set (ℝ×E)=>(e.s,actualGraphFaceJetSpacetime (actualGraphOddJet e.b (Y rP)))∈U) au).mp ev
 have ew:event∈W:=by
   have local_:actualAxisRepack.symm (actualGraphOddExtension e.b (Y rP),Y rP)∈W:=ev'.2
   simpa only [actualGraphOddExtension,if_pos posR.le] using local_
 have eqHeight:|reg rP|<(Y rP) 0:=by
   have cmp:=eb halfMem
   change e.b (Y rP)=v (Y rP) at cmp
   change |e.b (Y rP)|<(Y rP) 0
   rw [cmp];exact trap _ halfMem
 obtain ⟨aPos,bPos⟩:=trueNullRulersOnTheCompactPhysicalCutHU μ ν (reg rP) mp np (Y rP) eqHeight
 have actual:FF event∈c30rTod6GenuineTwoOpenPositiveAxes raw:=⟨room.1 ew,aPos,bPos⟩
 have timeHeight:|h (C (J p))|≤A.boost:=abst.symm ▸ heightB
 have gbound:|κ|≤A.gravity:=le_of_eq abgr.symm
 have fbound:(c30rGlobalL Qe e.s (X (FF event)))^(1/3:ℝ)≤A.factor:=by
   rw [abfa,es];exact (factor _ hf _ actual).2
 have vbound:‖c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet (velocity event)‖≤A.spin:=by rw [absp];exact (own event actual).2.1
 have ms:=measure κ ε rad σ squ ep radpos fixed y A e es germ der X μ ν mp np Q gActual raw W velocity room ag au
  joint (fun s ss z zs aa bb=>sameActual s ss ⟨zs,aa,bb⟩)
  (fun s ss z zs aa bb=>(factor s ss z ⟨zs,aa,bb⟩).1)
  (fun z zs aa bb=>(own z ⟨zs,aa,bb⟩).2.2)
  (xs _ actual).continuousAt (exterior _ actual) (own event actual).1 Rcut tile
  (es.symm ▸ tileMem) within footMem subCut axisSmall timeHeight fbound gbound vbound
 obtain ⟨rim,rimRead,_,_,_,transfer⟩:=ms
 have smallLast:|c30rTod6OriginalRimObserverLapse Qe rim.last|<η:=(price rim rad radpos.le rimRead).trans_lt ηreserve
 filter_upwards [transfer η smallLast] with j cheap
 exact fun N unit ortho=>cheap N ⟨unit,ortho⟩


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

/-- Every point, and every original unit normal, of this real parameter-
angle sector is small on all sufficiently late fillings at the single
fixed physical radius. The size of the sector and the choice of allowable
radii precede all graph/parameter sequences and all their samples. -/
theorem c30rTod6_the_actual_positive_metric_and_its_signed_extension_on_the_same_open_positive_quadrant_together_pay_all_late_physical_meridian_lapses_in_both_time_orientations
 (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(Q gActual:ℝ→Cov2)(raw:Opens E)
 (μ ν κ ε B τ M₀ cap dmax:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(ep:0<ε)(bn:0≤B)
 (tp:0<τ)(Mpos:1≤M₀)(cp:0<cap)(dp:0<dmax)(y:Ω)(O:Opens Ω)(yo:y∈O)
 (geom:c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry Q (fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) raw
   (c30rTod6ActualRegularAngularPoint (0,y)) μ ν)
 (orig:∀s∈I₀,EqOn (Q s) (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) (c30rTod6GenuineTwoOpenPositiveAxes raw))
 (sameActual:∀s∈I₀,EqOn (gActual s) (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) (c30rTod6GenuineTwoOpenPositiveAxes raw))
 (xs:∀z∈c30rTod6GenuineTwoOpenPositiveAxes raw,ContMDiffAt NativeSpaceTimeModel STModel ∞ X z)
 (v₀:ℝ)(vi:v₀∈I₀)(fb ab:ℝ)(fp:0≤fb)(ap:0≤ab)(velocity:E→Ω)
 (joint:∀s∈I₀,∀z∈raw,∀i j:Ix4,ContDiffAt ℝ ∞ (fun a:ℝ×E=>gActual a.1 a.2 i j) (s,z))
 (exterior:∀z∈c30rTod6GenuineTwoOpenPositiveAxes raw,X z∈H.outside)
 (factor:∀s∈I₀,∀z∈c30rTod6GenuineTwoOpenPositiveAxes raw,0<c30rGlobalL Qe s (X z) ∧ (c30rGlobalL Qe s (X z))^(1/3:ℝ)≤fb)
 (σ:ℝ)(squ:σ^2=1)
 (own:∀z,c30rTod6PhysicalNullRelabel μ ν z∈c30rTod6GenuineTwoOpenPositiveAxes raw→
    ContinuousAt velocity z ∧ ‖c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet (velocity z)‖≤ab ∧
    mfderiv STModel STModel X (c30rTod6PhysicalNullRelabel μ ν z)
      (c30rTod6PhysicalNullRelabel μ ν (c30rTod6TrueRegularBoostField (σ*κ) (velocity z) z))=H.T (X (c30rTod6PhysicalNullRelabel μ ν z))):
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
    c30rTod6_the_original_closed_parameter_rim_uses_its_signed_metric_for_reflection_and_its_actual_positive_family_for_every_true_normal_observation_in_both_stationary_hands
      Qe X Q gActual raw μ ν κ ε B τ M₀ cap dmax mp np kp ep bn tp Mpos cp dp y O yo geom orig sameActual xs v₀ vi fb ab fp ap velocity joint exterior factor σ squ own patch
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
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_closed_parameter_rim_uses_its_signed_metric_for_reflection_and_its_actual_positive_family_for_every_true_normal_observation_in_both_stationary_hands
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_positive_metric_and_its_signed_extension_on_the_same_open_positive_quadrant_together_pay_all_late_physical_meridian_lapses_in_both_time_orientations
