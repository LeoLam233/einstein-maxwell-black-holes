import C30RTod6TheGenuineRecedingPositiveEndFillingsSupplyTheirOwnSignedReflectedLimitAndAllItsTrueRegularCutGermsBeforeAnyRimOrParameterIsChosen
import C30RTod6TheActualSignedFiniteMeridianRecoversTheIdenticalUncutLimitGraphAndItsTrueSpacetimeEventWithoutUniformConvergenceAtMovingOriginalAngles
import C30RTod5TheSameActualOddFiniteOldGraphIsSmoothAndMaximalInItsOwnSignedLorentzRoomFromItsTruePositiveHalfAndOriginalJetReserve
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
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

private theorem sliceSameScalarFieldAtTrueClosedClock
 (g:ℝ×E→ℝ)(l:ℝ)(U:Set (ℝ×E))(W:Set E)(hs:ContDiffOn ℝ ∞ g U)
 (maps:MapsTo (fun x:E=>(l,x)) W U):ContDiffOn ℝ ∞ (fun x:E=>g (l,x)) W:=by
  let q:E→ℝ×E:=fun x=>(l,x)
  have qc:ContDiff ℝ ∞ q:=contDiff_const.prodMk contDiff_id
  change ContDiffOn ℝ ∞ (g ∘ q) W
  exact hs.comp qc.contDiffOn (show MapsTo q W U from maps)

private theorem readSameOddExtensionOnTruePositiveHalf (f:V→ℝ){x:V}
 (hx:x∈actualGraphFaceHalf):actualGraphOddExtension f x=f x:=by
  have h:0<x 0:=hx
  simp only [actualGraphOddExtension,if_pos h.le]

private theorem smoothZeroPhysicalHalfOnOwnSignedRoom
 (A:C30RTod6OneClosedPhysicalRimRoom)(W:Opens E)(room:A.U=I₀×ˢ(W:Set E))
 (e:A.RealHalf)(es:e.s=0):
 let u:=actualGraphOddExtension e.b
 ∃t>0,ContDiffOn ℝ ∞ u (ball A.z t) ∧
 (∀x∈ball A.z t, actualGraphTiltedWrittenJetResidual
    (fun i:Ix3=>actualGraphVerticalFrozenJetFlux (A.G 0) i.succ)
    (actualGraphVerticalOriginalLowerSource (A.G 0))
    (actualGraphFullJetDisplay u x) (graphCoreHessian u x)=0) ∧
 (∀x∈ball A.z t,0≤x 0→u x=e.b x) ∧ (∀x,x 0=0→u x=0) ∧
 (∀x∈closedBall A.z (A.d/2), A.m≤actualGraphNativeFullJetPressure (A.G 0) (actualGraphFullJetDisplay u x)):=by
 intro u
 let s:=e.s
 have si:s∈I₀:=by change e.s∈Icc (0:ℝ) 1; rw [es]; exact ⟨le_rfl,zero_le_one⟩
 let l:=c30rTod6LiftAClosedPhysicalParameter s
 have hit:c30rTod6ClosedPhysicalClock l=s:=c30rTod6_the_actual_closed_deformation_parameter_has_a_continuous_exact_lift_through_one_smooth_open_real_clock.2.2.2 s si
 let q:E→ℝ×E:=fun p=>(l,p)
 have qc:ContDiff ℝ ∞ q:=contDiff_const.prodMk contDiff_id
 have maps:MapsTo q (W:Set E) ((fun p:ℝ×E=>(c30rTod6ClosedPhysicalClock p.1,p.2)) ⁻¹' A.U):=by
   intro z hz;change (c30rTod6ClosedPhysicalClock l,z)∈A.U
   rw [hit,room];exact ⟨si,hz⟩
 have sc(i j:Ix4):ContDiffOn ℝ ∞ (fun p=>A.G s p i j) W:=by
   have gg:ContDiffOn ℝ ∞ (fun p:E=>A.G (c30rTod6ClosedPhysicalClock l) p i j) W:=
      sliceSameScalarFieldAtTrueClosedClock (fun v:ℝ×E=>A.G (c30rTod6ClosedPhysicalClock v.1) v.2 i j) l _ _ (A.smooth i j) maps
   simpa only [hit] using gg
 have inside(p:E)(hp:p∈W):(s,p)∈A.U:=room.symm ▸ ⟨si,hp⟩
 have rem(p:E)(hp:(s,p)∈A.U):p∈W:=by rw [room] at hp;exact hp.2
 have pp:=e.plane A.z (mem_ball_self (div_pos A.radpos (by norm_num))) A.seam
 obtain ⟨t,tp,us,law,pos⟩:=c30rTod5_the_same_positive_physical_old_graph_extends_smoothly_and_satisfies_its_true_nonstationary_maximal_equation_in_the_actual_signed_room
   (A.G s) W W.isOpen sc (fun p hp=>A.det (s,p) (inside p hp) si)
   (fun p hp=>A.sym (s,p) (inside p hp) si) (fun p hp=>A.lor (s,p) (inside p hp) si)
   e.refl e.b A.z A.seam e.trace (rem _ pp.1) pp.2 A.d A.m A.slope A.radpos A.pressure A.L e.posSmooth
   e.lips (fun p hp=>rem _ (e.event p hp)) e.price e.half
 refine ⟨t,tp,us,?_,pos,?_,?_⟩
 · simpa only [s,es] using law
 · intro x hx;change actualGraphOddExtension e.b x=0
   simp only [actualGraphOddExtension,if_pos hx.ge,e.trace x hx]
 · intro x hx;rw [←es];exact (e.price x hx).2

/-- The limiting roof is read at the actual original quotient point, even when its
angular label depends on the material time. Its signed chart is the regular
chart of that very section at parameter zero, with its original positive
pressure and full reflected maximal equation. -/
theorem c30rTod6_the_original_fixed_positive_gravity_meridian_of_the_same_uncut_final_section_has_its_actual_smooth_odd_extension_and_equation_in_the_physical_signed_zero_parameter_metric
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

 ∀{τ₀:ℝ}(N:RestActualOriginalPhysicalEndReceipt H τ₀){T:ℕ→Type*}[∀n,TopologicalSpace (T n)]
 (Pₙ:∀n,OpenPartialHomeomorph (C30RBase H) (T n))(uₙ:∀n,T n→ᵇℝ)(ψ:C30RBase H→ℝ)
 (q:V×ℝ→C30RBase H)(sign:ℝ),sign^2=1→Continuous ψ→Tendsto s atTop (𝓝 0)→
 (∀p,Tendsto (fun n=>uₙ n (Pₙ n p)) atTop (𝓝 (ψ p)))→
 (∀x∈D,Continuous (fun t:ℝ=>q (x,t)) ∧ ∀ᶠn in atTop,|u n x|≤B ∧
   (∀t:ℝ,q (x,t)∈(Pₙ n).source) ∧ (∀t:ℝ,sign*t=uₙ n (Pₙ n (q (x,t))) ↔ t=u n x))→
 (∀p∈U,∀t:ℝ,|t|≤B→X (flight t p)=(N.product (sign*t,q (C p,t))).val)→
 ∃(d:ℕ→ℕ)(h:V→ℝ)(ρ w:P→ℝ)(e:A.RealHalf)(rad:ℝ),
 let signed:=actualGraphOddExtension e.b
 let t:=fun p:P=>κ*h (C p)
 let Up:Set P:=Ioo (0:ℝ) (r/2)×ˢ(small:Set Ω)
 let Vr:Set P:=Ioo (0:ℝ) r×ˢ(small:Set Ω)
 let R:=fun q:P=>(q.1*Real.cosh (t q),q.2)
 let Y:=c30rTod6ActualRegularAngularPoint
 StrictMono d ∧ e.s=0 ∧ ContDiffOn ℝ ∞ h D ∧
 (∀x∈D,Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) x) atTop (𝓝 (actualGraphFullJetDisplay h x))) ∧
 (∀x∈D,sign*h x=ψ (q (x,h x))) ∧
 (∀p∈U,X (flight (h (C p)) p)=(N.product (ψ (q (C p,h (C p))),q (C p,h (C p)))).val) ∧
 0<rad ∧ ContDiffOn ℝ ∞ signed (ball z rad) ∧
 (∀x∈ball z rad,actualGraphTiltedWrittenJetResidual
  (fun i:Ix3=>actualGraphVerticalFrozenJetFlux (K 0) i.succ) (actualGraphVerticalOriginalLowerSource (K 0))
  (actualGraphFullJetDisplay signed x) (graphCoreHessian signed x)=0) ∧
 (∀x,x 0=0→signed x=0) ∧ (∀x∈closedBall z (A.d/2), A.m≤actualGraphNativeFullJetPressure (K 0) (actualGraphFullJetDisplay signed x)) ∧
 ContDiffOn ℝ ∞ ρ Up ∧ ContDiffOn ℝ ∞ w Up ∧
 (∀p∈Up,(ρ p,p.2)∈Vr ∧ ρ p*Real.cosh (t (ρ p,p.2))=p.1 ∧ w p=ρ p*Real.sinh (t (ρ p,p.2))) ∧
 EqOn signed (w∘c30rTod6TrueRegularSpatialFoot) (ball z b∩actualGraphFaceHalf) ∧
 ∀p∈Vr,Y (R p)∈ball z b∩actualGraphFaceHalf→
  signed (Y (R p))=p.1*Real.sinh (t p) ∧ 0<deriv (fun l:ℝ=>l*Real.cosh (t (l,p.2))) p.1:=by
 classical
 intro K G C U z flight patch
 obtain ⟨W,A,S,r,b,ys,so,rp,rc,bp,bd,ab,geometry,Ag,Au,Ac,Az,At,Af,Ak,As,build⟩:=
  c30rTod6_the_same_measured_actual_receding_compact_graphs_produce_their_own_signed_regular_half_limit_on_one_preselected_physical_end_room
   Qe X Q raw μ ν κ ε B τ M₀ cap dmax mp np kp ep bn tp Mpos cp dp y O yo geom orig xs v₀ vi tb fb gb ab tp' fp gp ap patch
 refine ⟨W,A,S,r,b,ys,so,rp,rc,bp,bd,ab,geometry,Ag,Au,Ac,Az,At,Af,Ak,As,?_⟩
 intro D maps δ s u F a δp sd cov ah exh cost τ₀ N T ht Pₙ uₙ ψ q sign sig cont vanish native own writer
 obtain ⟨d,s₀,h,ρ,w,e,dm,_s₀,sc,hC,jets,law,moving,es,rc₀,wc,prices,faces,bz,germ⟩:=
  build D maps δ s u F a δp sd cov ah exh cost
 have s₀z:s₀=0:=tendsto_nhds_unique sc (vanish.comp dm.tendsto_atTop)
 have ez:e.s=0:=es.trans s₀z
 obtain ⟨rad,rp',us,eqn,pos,trace,price⟩:=smoothZeroPhysicalHalfOnOwnSignedRoom A W Au e ez
 have chosen(x:V)(xo:x∈D): sign*h x=ψ (q (x,h x)) ∧ |h x|≤B:=by
   have t:Tendsto (fun n=>u (d n) x) atTop (𝓝 (h x)):=
     (show Continuous (fun j:ActualGraphFullJet=>j.2.1) from continuous_fst.comp continuous_snd).continuousAt.tendsto.comp (jets x xo)
   have pp:=dm.tendsto_atTop.eventually (own x xo).2
   have xx:=c30rTod6_the_actual_smoothed_positive_meridian_limit_and_the_original_final_section_give_one_and_the_same_event_even_when_the_original_angle_rotates
     N (fun n=>Pₙ (d n)) (fun n=>uₙ (d n)) ψ (fun v=>q (x,v)) (fun n=>u (d n) x) (h x) sign sig
     (own x xo).1 cont (pp.mono (fun _ h=>h.2)) (fun p=>(native p).comp dm.tendsto_atTop) t
   exact ⟨xx.1,le_of_tendsto t.abs (pp.mono (fun _ h=>h.1))⟩
 refine ⟨d,h,ρ,w,e,rad,dm,ez,hC,jets,fun x hx=>(chosen x hx).1,?_,rp',?_,?_,trace,?_,rc₀,wc,prices,?_,?_⟩
 · intro p hp
   have obs:=chosen (C p) (maps hp)
   exact (writer p hp (h (C p)) obs.2).trans (congrArg (fun s=> (N.product (s,q (C p,h (C p)))).val) obs.1)
 · simpa only [Az] using us
 · simpa only [Az,Ag] using eqn
 · simpa only [Az,Ag] using price
 · intro x hx;exact (ite_eq_left (le_of_lt (show 0<x 0 from hx.2))).trans (faces hx)
 · intro p hp hit
   have gg:=germ p hp hit
   exact ⟨(readSameOddExtensionOnTruePositiveHalf e.b hit.2).trans gg.1.eq_of_nhds,gg.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_fixed_positive_gravity_meridian_of_the_same_uncut_final_section_has_its_actual_smooth_odd_extension_and_equation_in_the_physical_signed_zero_parameter_metric
