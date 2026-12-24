import C30RTod6ARealPositiveEndSectorWithItsOriginalUncutClockPaysTheFixedRadiusLapseOfNativeCompactRootsWithoutAnyIndependentMetricChartOrObserverInputs
import C30RTod6TheActualPositiveFiniteFillingSequenceWhoseRegisteredHeightsConvergeToTheOriginalFinalSectionProducesItsSmoothOddSignedGraphAndItsOriginalSpacetimeEventsOnOneOpenRoom
import C30RSeatSpin.OriginalPhysicalTheSameTrueFiniteMeridianAndItsNormalizedRoofHaveIdenticalRawFourCoordinates
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V"=>SpaceModel
local notation "E"=>SpaceTimeModel
local notation "Ω"=>(ℝ×ℝ)
local notation "I₀"=>Icc (0:ℝ) 1
universe uT
variable {M S Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace Y]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "R0" => (ℝ×Ω)
private theorem trueFlightComponentsOnTheUncutSectionMA (t:ℝ)(x:V):
 let z:=actualAxisRepack.symm (t,x)
 axisRead 0 z=t ∧ axisRead 1 z=x 0 ∧ axisRead 2 z=x 1 ∧ axisRead 3 z=x 2:=by
 intro z;obtain ⟨h₀,hs⟩:=c30rLead14_actualAxisRepack_symm_reads_all_slots (t,x)
 exact ⟨h₀,hs 0,hs 1,hs 2⟩

/-- A real positive-material chart for this very uncut section: signed metric,
odd height and equation on its true unscaled ball, along with the two scalar
radii, the angular foot and the genuine original event of the meridian. -/
def C30RTod6TheTrueUnscaledPositiveSignedRoomReadsItsOwnUncutSection
 (Qe:ActualNormalizedErnstPotentials H)(N:RestActualOriginalPhysicalEndReceipt H τ)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(act:StationaryFlow Y)
 (X:E→M)(g:ℝ→Cov2)(κ μ ν σ:ℝ)(y:Ω)(ψ:C30RBase H→ℝ):Prop:=
 let G:=fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g s))
 let K:=fun s=>actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (G s)
 let Yp:=c30rTod6ActualRegularAngularPoint
 let z:=Yp (0,y)
 ∃(raw W:Opens E)(A:C30RTod6OneClosedPhysicalRimRoom)(small:Opens Ω)(r b rad:ℝ)(v ρ w:R0→ℝ)(e₀:A.RealHalf),
 let signed:=actualGraphOddExtension e₀.b
 let Vr:Set R0:=Ioo (0:ℝ) r×ˢ(small:Set Ω)
 let Up:Set R0:=Ioo (0:ℝ) (r/2)×ˢ(small:Set Ω)
 let clock:=fun a:R0=>κ*v a
 let R:=c30rTod6MovingTrueRindlerSpace clock
 let q:=fun a:R0=>e.symm (-Real.log a.1,act.eval (-v a) (k.symm a.2))
 y∈small ∧ 0<r ∧ 0<b ∧ 0<rad ∧
 c30rTod6MeasuredClosedPhysicalChart G (fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) μ ν raw W ∧
 A.G=K ∧ A.U=I₀×ˢ(W:Set E) ∧ A.z=z ∧ e₀.s=0 ∧
 ContDiffOn ℝ ∞ signed (ball z rad) ∧
 (∀x∈ball z rad,actualGraphTiltedWrittenJetResidual
  (fun i:Ix3=>actualGraphVerticalFrozenJetFlux (K 0) i.succ) (actualGraphVerticalOriginalLowerSource (K 0))
  (actualGraphFullJetDisplay signed x) (graphCoreHessian signed x)=0) ∧
 (∀x:V,x 0=0→signed x=0) ∧
 (∀x∈closedBall z (A.d/2),A.m≤actualGraphNativeFullJetPressure (K 0) (actualGraphFullJetDisplay signed x)) ∧
 ContDiffOn ℝ ∞ ρ Up ∧ ContDiffOn ℝ ∞ w Up ∧
 (∀p∈Up,(ρ p,p.2)∈Vr ∧ ρ p*Real.cosh (clock (ρ p,p.2))=p.1 ∧ w p=ρ p*Real.sinh (clock (ρ p,p.2))) ∧
 EqOn signed (w∘c30rTod6TrueRegularSpatialFoot) (ball z b∩actualGraphFaceHalf) ∧
 ∀p∈Vr, q p∈e.source ∧ e (q p)=(-Real.log p.1,act.eval (-v p) (k.symm p.2)) ∧ p.2∈k.target ∧ σ*v p=ψ (q p) ∧
  c30rTod6PhysicalNullRelabel μ ν (actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime clock p,Yp (R p)))∈c30rTod6GenuineTwoOpenPositiveAxes raw ∧
  X (c30rTod6PhysicalNullRelabel μ ν (actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime clock p,Yp (R p))))=
    (N.product (ψ (q p),q p)).val ∧
  (Yp (R p)∈ball z b∩actualGraphFaceHalf →
    signed (Yp (R p))=p.1*Real.sinh (clock p) ∧ 0<deriv (fun l:ℝ=>l*Real.cosh (clock (l,p.2))) p.1)

/-- Native compact zeros read on their own unchanged page suffice. No sequence
of already-reflected roofs, artificial lapse, or separate limiting graph is an input. -/
theorem c30rTod6_the_true_positive_gravity_sector_of_the_registered_original_compact_roots_produces_the_actual_signed_chart_of_the_same_final_section_and_keeps_its_real_unscaled_hyperbolic_radius
 (Qe:ActualNormalizedErnstPotentials H)(N:RestActualOriginalPhysicalEndReceipt H τ)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(act:StationaryFlow Y)
 (X:E→M)(g:ℝ→Cov2)(g₁:Cov2)(Omega:Opens E)(κ μ ν B σ lo:ℝ)(kp:0<κ)(mp:0<μ)(np:0<ν)(bn:0≤B)
 (squ:σ^2=1)(y:Ω)(angular:ℝ×Ω→Ω)
 (data:c30rTod6TheTruePhysicalEndHasAllFixedSectorInputsOnItsOwnFoot Qe X g g₁ Omega y κ σ angular)
 (obs:c30rTod6OneGenuineSelectedEndChartHasItsOwnCenteredPhysicalObserverBook Qe X g Omega κ μ ν B y)
 (clock:∀raw:Opens E,c30rTod5LiftArmScreen y∈raw→c30rTod6TheOriginalPuncturedMaterialClockWorksOnEveryTruePositiveCompactSupport H N e k act X raw μ ν κ σ lo y)
 (target:∀r>lo,∀m:Y,(r,m)∈e.target):
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 ∃ε₀>0,∀ε∈Ioc (0:ℝ) ε₀,
 let q:=fun x:V×ℝ=>e.symm (-Real.log (ε*x.1 0),act.eval (-x.2) (k.symm (y+ε • (x.1 1,x.1 2))))
 ∀{T:ℕ→Type uT}[∀n,TopologicalSpace (T n)][∀n,T2Space (T n)][∀n,ChartedSpace V (T n)][∀n,IsManifold CutModel ∞ (T n)]
 (A:∀n,ActualSpatialMetricAtlas (T n))(D:∀n,ActualFillingNativeADMAtlas (A n))(P:∀n,OpenPartialHomeomorph (C30RBase H) (T n))
 (δ:ℝ)(s levels cuts:ℕ→ℝ),(∀n,s n∈Icc δ 1)→0≤δ→Tendsto cuts atTop atTop→
 ∀u:∀n,T n→ᵇℝ,(∀n p,ContDiffOn ℝ ∞ (u n∘((A n).chart p).symm) ((A n).chart p).target)→
 (∀n,(D n).pressureAdmissible (levels n) (u n))→(∀n,actualFillingCompactADMPhysicalResidual (A n) (D n) (levels n) (u n)=0)→
 (∀n p x,x∈((A n).chart p).target→∃L:E≃L[ℝ]E,∀v w,chartB ((D n).metricAt (levels n) p) (actualAxisRepack.symm (0,x)) v w=graphMinkowskiPair (L v) (L w))→
 let U:=fun n:ℕ=>c30rTod6EntireOriginalMovingAnnulus k y ε (cuts n) lo
 (∀n p x,p∈(P n).source→x∈(P n).source→x∈(extChartAt CutModel p).source→let j:=extChartAt CutModel p
  P n x∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n x)=j x ∧ ∀t:ℝ,(D n).metricAt (levels n) (P n p) (actualAxisRepack.symm (t,j x))=c30rGSharpFromOriginal N Qe p (s n) (actualAxisRepack.symm (t,j x)))→
 (∀n,∀x∈U n,∀t:ℝ,q (x,t)∈(P n).source ∧ ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel ∞ q (x,t))→
 (∀n,∃h:V→ℝ,ContDiffOn ℝ ∞ h (U n) ∧ ∀x∈U n,|h x|≤B ∧ (∀t:ℝ,σ*t=u n (P n (q (x,t))) ↔ t=h x))→

 ∀ψ:C30RBase H→ℝ,Continuous ψ→Tendsto s atTop (𝓝 0)→
 (∀p,Tendsto (fun n=>u n (P n p)) atTop (𝓝 (ψ p)))→
 C30RTod6TheTrueUnscaledPositiveSignedRoomReadsItsOwnUncutSection Qe N e k act X g κ μ ν σ y ψ:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 obtain ⟨raw,fb,ab,centre,_inc,fp,ap,own,wedge,orig,ph,joint,factor,push⟩:=data
 have geom:=wedge μ ν mp np
 obtain ⟨vField,rows,gs,vs,hA,hB,hψ⟩:=own
 have xs:∀z∈c30rTod6GenuineTwoOpenPositiveAxes raw,ContMDiffAt NativeSpaceTimeModel STModel ∞ X z:=fun z hz=>(rows z hz).1.1
 have all:=c30rTod6_the_actual_prescribed_finite_end_receiver_keeps_its_own_original_event_metric_and_parameter_for_all_the_native_height_measurements_of_the_same_receding_compact_maximal_roots (τ:=τ) H Qe X g Omega κ μ ν B kp mp np bn y obs
 obtain ⟨tm,m,tp,mp',measure⟩:=all
 obtain ⟨S₀,sc,covers,prep⟩:=measure (closedBall (0:V) 1) (isCompact_closedBall _ _)
 obtain ⟨ε₁,e1p,Z,measure⟩:=prep N e k act raw g₁ ⟨vField,rows,gs,vs,hA,hB,hψ⟩ σ lo (clock raw centre)
 let K₄:Set E:=actualAxisRepack.symm '' ((Icc (-B) B)×ˢS₀)
 have k₄:IsCompact K₄:=(isCompact_Icc.prod sc).image actualAxisRepack.symm.continuous
 obtain ⟨ε₂,e2p,Z',inZ,reads⟩:=clock raw centre K₄ k₄
 refine ⟨min ε₁ ε₂,lt_min e1p e2p,?_⟩
 intro ε he q T _ _ _ _ A D P δ s levels cuts belongs dp cutLimit u smooth pressure zero lor U retained fields roots ψ cont vanish native
 have he₁:ε∈Ioc (0:ℝ) ε₁:=⟨he.1,he.2.trans (min_le_left _ _)⟩
 have he₂:ε∈Ioc (0:ℝ) ε₂:=⟨he.1,he.2.trans (min_le_right _ _)⟩
 obtain ⟨lands,same,box,pick⟩:=measure ε he₁
 obtain ⟨isO,ne,sub,pos,O₁,cap,atY,_,cp,maps,flights⟩:=
   c30rTod6_the_same_actual_compact_support_used_to_measure_the_receding_fillings_already_contains_every_signed_positive_flight_needed_to_produce_their_rim_limit
    μ ν κ ε B kp he.1 y ⊤ (by trivial) Z raw S₀ covers lands box
 let Dpos:Opens V:=⟨ball (0:V) 1∩{x|0<x 0},isO⟩
 let C:=fun a:R0=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (a-(0,y))
 let flight:=fun t (p:R0)=>c30rTod6PhysicalNullRelabel μ ν (c30rTod5ActualRegularPositiveFiniteZoom κ ε y (actualAxisRepack.symm (t,C p)))
 let G:=fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g s))
 obtain ⟨W,RR,S,r,b,ys,so,rp,rc,bp,_bd,_ab,room,Rg,Ru,_Rc,Rz,_Rt,_Rf,_Rg,_Rs,make⟩:=
  c30rTod6_the_original_fixed_positive_gravity_meridian_of_the_same_uncut_final_section_has_its_actual_smooth_odd_extension_and_equation_in_the_physical_signed_zero_parameter_metric
   Qe X G raw μ ν κ ε B tm m cap 1 mp np kp he.1 bn tp mp' cp zero_lt_one y O₁ atY geom orig xs 0 ⟨le_rfl,zero_le_one⟩ B fb κ ab bn fp kp.le ap flights
 obtain ⟨h,F,a,fiber,_old,exh,cover,caps,cost⟩:=
    pick Dpos ne sub pos A D P δ s levels cuts belongs dp cutLimit u smooth pressure zero lor retained fields roots
 have dimensions(x:V)(hx:x∈Dpos):ε*x 0∈Ioo (0:ℝ) (Real.exp (-lo)) ∧ y+ε • (x 1,x 2)∈k.target:=by
   have useS:=covers (sub hx)
   let z:=actualAxisRepack.symm ((0:ℝ),x)
   obtain ⟨ct,h₀,h₁,h₂⟩:=trueFlightComponentsOnTheUncutSectionMA 0 x
   have time₀:(0:ℝ)∈Icc (-B) B:=⟨neg_nonpos.mpr bn,bn⟩
   have zZ:z∈Z':=inZ ⟨⟨(0,x),⟨time₀,useS⟩,rfl⟩,by change 0<axisRead 1 z; exact (show 0<x 0 from pos x hx).trans_eq h₀.symm⟩
   have rd:=reads ε he₂ z zZ
   have st:ε*x 0∈Ioo (0:ℝ) (Real.exp (-lo)) ∧ y+ε • (x 1,x 2)∈k.target:=by
     simpa only [z,c30rTod5FiniteZoomMaterialRadius,c30rTod5FiniteZoomMaterialAngle,h₀,h₁,h₂] using And.intro rd.2.1 rd.2.2.1
   exact st
 have avail(x:V)(hx:x∈Dpos):∀ᶠ n in atTop,x∈U n:=by
   have st:=dimensions x hx
   filter_upwards [cutLimit.eventually_gt_atTop (-Real.log (ε*x 0))] with n hn
   exact ⟨⟨(Real.lt_log_iff_exp_lt st.1.1).mp (by linarith only [hn]),st.1.2⟩,st.2⟩
 have owners(x:V)(hx:x∈Dpos):Continuous (fun t:ℝ=>q (x,t)) ∧ ∀ᶠ n in atTop,|h n x|≤B ∧ (∀t:ℝ,q (x,t)∈(P n).source) ∧ (∀t:ℝ,σ*t=u n (P n (q (x,t))) ↔ t=h n x):=by
   obtain ⟨n,hn⟩:=(avail x hx).exists
   have cf:Continuous (fun t:ℝ=>q (x,t)):=continuous_iff_continuousAt.mpr (fun t=>
     ((fields n x hn t).2.continuousAt).comp ((continuous_const.prodMk continuous_id).continuousAt))
   exact ⟨cf,(avail x hx).mono (fun n hn=>⟨(fiber n x hn).1,fun t=>(fields n x hn t).1,(fiber n x hn).2⟩)⟩
 have wr(p:R0)(hp:p∈Ioo (0:ℝ) cap×ˢ(O₁:Set Ω))(t:ℝ)(ht:|t|≤B):X (flight t p)=(N.product (σ*t,q (C p,t))).val:=by
   have inside:=maps hp
   have xZ:=box (C p) (covers (sub inside)) (pos _ inside) t ht
   have rawRead:=same _ xZ
   dsimp only [flight]
   rw [(c30rTod5_the_true_signed_finite_zoom_reads_both_original_null_units_and_its_actual_regular_clock_on_the_whole_positive_ratio_room μ ν κ ε kp he.1 y).2.1]
   simpa only [ContinuousLinearEquiv.apply_symm_apply] using rawRead.symm
 obtain ⟨d,h₀,ρ,w,e₀,rad,mono,e₀z,_sm,jets,clockEq,ev,rp',signedC,eqn,trace,price,ρC,wC,inv,eqOn,mer⟩:=
    make Dpos maps δ s h F a dp belongs cover (fun j=>(caps j).1) exh cost N P u ψ q σ squ cont vanish native owners wr
 let v:=fun p:R0=>h₀ (C p)
 let clock₀:=fun p:R0=>κ*v p
 refine ⟨raw,W,RR,S,r,b,rad,v,ρ,w,e₀,ys,rp,bp,rp',room,Rg,Ru,Rz,e₀z,signedC,eqn,trace,price,ρC,wC,inv,eqOn,?_⟩
 intro p hp
 have bigger:p∈Ioo (0:ℝ) cap×ˢ(O₁:Set Ω):=⟨⟨hp.1.1,hp.1.2.trans rc⟩,so hp.2⟩
 have ori:=c30rTod2_the_original_affine_meridian_radius_and_both_angles_are_exactly_recovered_from_its_own_normalized_positions ε he.1 y p
 have qr:ε*C p 0=p.1:=congrArg Prod.fst ori
 have qa:y+ε • (C p 1,C p 2)=p.2:=congrArg Prod.snd ori
 have qq:q (C p,v p)=e.symm (-Real.log p.1,act.eval (-v p) (k.symm p.2)):=by dsimp only [q];rw [qr,qa]
 have clockEq₀:=clockEq (C p) (maps bigger)
 have event: X (flight (v p) p)=(N.product (ψ (q (C p,v p)),q (C p,v p))).val:=ev p bigger
 have columns:=c30rTod2_the_same_hyperbolic_material_meridian_and_normalized_roof_write_all_four_identical_raw_original_coordinates ε μ ν κ he.1 kp y h₀ p
 have cols:c30rTod6PhysicalNullRelabel μ ν (actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime clock₀ p,c30rTod6ActualRegularAngularPoint (c30rTod6MovingTrueRindlerSpace clock₀ p)))=flight (v p) p:=by
    dsimp only [flight];rw [(c30rTod5_the_true_signed_finite_zoom_reads_both_original_null_units_and_its_actual_regular_clock_on_the_whole_positive_ratio_room μ ν κ ε kp he.1 y).2.1]
    exact columns
 have dim:=dimensions (C p) (maps bigger)
 rw [qr,qa] at dim
 have deep:lo < -Real.log p.1:=by
   have hp':Real.log p.1 < -lo := (Real.log_lt_iff_lt_exp dim.1.1).mpr dim.1.2
   linarith only [hp']
 have foot:=target _ deep (act.eval (-v p) (k.symm p.2))
 have seqCap:Tendsto (fun n=>h (d n) (C p)) atTop (𝓝 (v p)) :=
     (show Continuous (fun j:ActualGraphFullJet=>j.2.1) from continuous_fst.comp continuous_snd).continuousAt.tendsto.comp (jets (C p) (maps bigger))
 have bounded:|v p|≤B:=le_of_tendsto seqCap.abs (mono.tendsto_atTop.eventually ((owners _ (maps bigger)).2.mono (fun n hn=>hn.1)))
 have rawAt:=flights p bigger (v p) bounded
 rw [qq] at event
 refine ⟨e.symm.map_source foot,e.right_inv foot,dim.2,clockEq₀.trans (congrArg ψ qq),cols.symm ▸ rawAt,(congrArg X cols).trans event,?_⟩
 exact mer p hp
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_positive_gravity_sector_of_the_registered_original_compact_roots_produces_the_actual_signed_chart_of_the_same_final_section_and_keeps_its_real_unscaled_hyperbolic_radius
