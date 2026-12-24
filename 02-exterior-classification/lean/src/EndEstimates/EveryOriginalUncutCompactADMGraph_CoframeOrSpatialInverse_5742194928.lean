import C30RTod6TheActualSpacelikeEventsOfOneUncutPhysicalFillingProduceTheirOwnSmoothOpenSpatialInverseAndOneTrueHeightInEveryTimelikeReceivingClock
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

private theorem receivingPairRescale6 (G:Cov2)(z:E)(u v:E)(r:ℝ):
 chartB (fun t=>r • G t) z u v=r*chartB G z u v:=by
 simp only [chartB_eval,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _;ring

private theorem receivingMinkowskiScalePair6 (u v:E)(r:ℝ)(rp:r≠0):
 graphMinkowskiPair (c30rAmbientDilation r rp u) (c30rAmbientDilation r rp v)=r^2*graphMinkowskiPair u v:=by
 change -(r*u 0*(r*v 0))+∑i:Ix3,r*u i.succ*(r*v i.succ)=r^2*(-(u 0*v 0)+∑i:Ix3,u i.succ*v i.succ)
 rw [mul_add,mul_neg,Finset.mul_sum]
 have eq(j:Ix4):r*u j*(r*v j)=r^2*(u j*v j):=by ring
 simp only [eq]

private theorem theOriginalADMFrameIsAlreadyForcedByTheTrueRescaledPhysicalIsometry6
 (G B:Cov2)(z:E)(F:E→E)(β:ℝ)(bp:0<β)(gd:(G z).det≠0)
 (iso:WrittenIsometryAt (fun y=>β^2 • G y) B F z)
 (L:E≃L[ℝ]E)(lor:∀v w,chartB B (F z) v w=graphMinkowskiPair (L v) (L w)):
 ∃I:E≃L[ℝ]E,∀v w,chartB G z v w=graphMinkowskiPair (I v) (I w):=by
 let J:=fderiv ℝ F z
 have eq(a b:E):chartB B (F z) (J a) (J b)=β^2*chartB G z a b:=
   (iso.pair a b).trans (receivingPairRescale6 G z a b (β^2))
 have bn:β^2≠0:=pow_ne_zero _ bp.ne'
 have ji:Injective J:=by
   intro u v same
   apply horizon_chartB_injective_of_det G z (isUnit_iff_ne_zero.mpr gd)
   ext w
   apply mul_left_cancel₀ bn
   rw [←eq,←eq,same]
 let J':E≃L[ℝ]E:=(LinearEquiv.ofBijective J.toLinearMap ⟨ji,LinearMap.injective_iff_surjective.mp ji⟩).toContinuousLinearEquiv
 let r:=β⁻¹
 let I:=J'.trans (L.trans (c30rAmbientDilation r (inv_ne_zero bp.ne')))
 refine ⟨I,fun a b=>?_⟩
 change chartB G z a b=graphMinkowskiPair (c30rAmbientDilation r (inv_ne_zero bp.ne') (L (J a))) (c30rAmbientDilation r (inv_ne_zero bp.ne') (L (J b)))
 rw [receivingMinkowskiScalePair6,←lor,eq]
 change _=(β⁻¹)^2*(β^2*_)
 field_simp

/-- Starting with the original compact solution and a genuine coordinate map
F, construct the new spatial inverse and the graph itself. In particular
neither R, the new height, a Lorentz frame for the original ADM book, nor any
mean-curvature or observer premise on the receiving page is external. -/
theorem c30rTod6_the_true_uncut_compact_ADM_zero_in_any_actual_timelike_receiving_chart_builds_its_own_open_spatial_graph_and_its_real_regular_maximal_future_normal_without_a_second_spatial_inverse
 {T:Type*}[TopologicalSpace T][T2Space T][ChartedSpace V T][IsManifold CutModel ∞ T]
 (A:ActualSpatialMetricAtlas T)(D:ActualFillingNativeADMAtlas A)(s:ℝ)(p:T)(u:T→ᵇℝ)
 (C:∀q,ContDiffOn ℝ ∞ (u∘(A.chart q).symm) (A.chart q).target)
 (P:D.pressureAdmissible s u)(zero:actualFillingCompactADMPhysicalResidual A D s u=0)
 (O:Opens V)(inside:(O:Set V)⊆(A.chart p).target)(a:V)(oa:a∈O)
 (B:Cov2)(U:Opens E)(bc:∀i k,ContDiffOn ℝ ∞ (fun z=>B z i k) U)
 (bd:∀z∈U,(B z).det≠0)(sy:∀z∈U,(B z).transpose=B z)
 (F:E→E)(β:ℝ)(bp:0<β):
 let G:=D.metricAt s p
 let h:V→ℝ:=u∘(A.chart p).symm
 let j:=actualGraphTiltedRepackImmersion h
 let Z:=F∘j
 MapsTo Z O U→
 (∀y∈O,ContDiffAt ℝ ∞ F (j y))→
 (∀y∈O,WrittenIsometryAt (fun t=>β^2 • G t) B F (j y))→
 (∀z∈U,∃L:E≃L[ℝ]E,∀v w,chartB B z v w=graphMinkowskiPair (L v) (L w))→
 (∀y∈O,chartB B (Z y) (eAxis 0) (eAxis 0)<0)→
 ∃(e:OpenPartialHomeomorph V V)(w:V→ℝ),a∈e.source ∧ e.source⊆O ∧
 (∀y,e y=(actualAxisRepack (Z y)).2) ∧ (∀x,w x=(actualAxisRepack (Z (e.symm x))).1) ∧
 ContDiffOn ℝ ∞ e.symm e.target ∧ ContDiffOn ℝ ∞ w e.target ∧
 ∀x∈e.target,let k:=actualGraphTiltedRepackImmersion w;let v:=stationaryGraphNormalCoord B (actualGraphVerticalPhysicalSlope w)∘k
 k x=Z (e.symm x) ∧ 0<stationaryGraphPressure B (actualGraphVerticalPhysicalSlope w) (k x) ∧
 chartB B (k x) (v x) (v x)= -1 ∧ chartB B (k x) (v x) (eAxis 0)<0 ∧
 (∀b:V,chartB B (k x) (v x) (fderiv ℝ k x b)=0) ∧ actualGraphImmersionMaximalGauge B k v x=0:=by
 intro G h j Z within_ sf iso target tim
 have atT(y:V):G (j y)=G (actualFillingNativeADMRead p y):=by
   simp only [G,j,actualGraphTiltedRepackImmersion,actualFillingNativeADMRead,ActualFillingNativeADMAtlas.metricAt,ContinuousLinearEquiv.apply_symm_apply]
 have gd(y:V)(oy:y∈O):(G (j y)).det≠0:=by
   rw [atT y];exact (actualFilling_native_ADM_metric_same_negative_and_symmetric D s p y (inside oy)).1.ne
 have fr(y:V)(oy:y∈O):∃L:E≃L[ℝ]E,∀v b,chartB G (j y) v b=graphMinkowskiPair (L v) (L b):=by
   obtain ⟨L,bl⟩:=target _ (within_ oy)
   exact theOriginalADMFrameIsAlreadyForcedByTheTrueRescaledPhysicalIsometry6 G B (j y) F β bp (gd y oy) (iso y oy) L bl
 have fiber(y:V)(oy:y∈O):∃L:E≃L[ℝ]E,∀v b,chartB G (actualAxisRepack.symm (0,y)) v b=graphMinkowskiPair (L v) (L b):=by
   obtain ⟨L,bl⟩:=fr y oy
   refine ⟨L,?_⟩
   intro v b
   calc
     chartB G (actualAxisRepack.symm (0,y)) v b = chartB G (j y) v b := by simp only [chartB_eval,atT y,actualFillingNativeADMRead]
     _ = graphMinkowskiPair (L v) (L b) := bl v b
 have old:=c30rTod6_each_actual_compact_ADM_zero_already_pays_its_own_smooth_future_normal_induced_Gram_and_geometric_zero_trace_everywhere_in_the_uncut_original_stationary_room A D s p u C P zero O inside G h (fun _ _=>rfl) (fun _ _ _=>rfl) fiber
 have rs(y:V)(oy:y∈O):ContDiffAt ℝ ∞ h y:=old.1.contDiffAt (O.isOpen.mem_nhds oy)
 have js(y:V)(oy:y∈O):ContDiffAt ℝ ∞ j y:=actualAxisRepack.symm.contDiff.contDiffAt.comp y ((rs y oy).prodMk contDiffAt_id)
 have zs:ContDiffOn ℝ ∞ Z O:=fun y oy=>((sf y oy).comp y (js y oy)).contDiffWithinAt
 have pos(y:V)(oy:y∈O)(v:V)(vn:v≠0):0<chartB B (Z y) (fderiv ℝ Z y v) (fderiv ℝ Z y v):=by
   let J:=fderiv ℝ j y
   let N:=(stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h)∘j) y
   have nv:J v≠0:=by
     intro bad
     have t:=congrArg (fun z:E=>(actualAxisRepack z).2) bad
     rw [show J v=actualAxisRepack.symm (fderiv ℝ h y v,v) from actualGraph_same_tilted_repack_immersion_true_differential h y v ((rs y oy).differentiableAt (by simp))] at t
     exact vn (by simpa only [ContinuousLinearEquiv.apply_symm_apply,map_zero,Prod.snd_zero] using t)
   obtain ⟨_,_,unit,_,orth,_⟩:=old.2.2 y oy
   obtain ⟨L,read⟩:=fr y oy
   have pw:0<chartB G (j y) (J v) (J v):=by
     rw [read]
     exact actualGraph_minkowski_orthogonal_to_unit_timelike_positive (L N) (L (J v)) ((read N N).symm.trans unit)
       ((read N (J v)).symm.trans (orth v)) (fun l=>nv (L.injective (l.trans L.map_zero.symm)))
   have dz:fderiv ℝ Z y=(fderiv ℝ F (j y)).comp J:=fderiv_comp y ((sf y oy).differentiableAt (by simp)) ((js y oy).differentiableAt (by simp))
   rw [dz]
   change 0<chartB B (F (j y)) (fderiv ℝ F (j y) (J v)) (fderiv ℝ F (j y) (J v))
   rw [(iso y oy).pair,receivingPairRescale6]
   exact mul_pos (sq_pos_of_pos bp) pw
 obtain ⟨e,w,ea,es,ew,timeW,ers,ws,graph⟩:=c30rTod6_a_genuine_spacelike_physical_immersion_has_its_own_smooth_spatial_reparameterization_and_its_true_single_height_in_every_timelike_receiving_clock B Z O a oa zs pos tim
 refine ⟨e,w,ea,es,ew,timeW,ers,ws,?_⟩
 intro x hx k v
 have ey:e.symm x∈O:=es (e.map_target hx)
 have xs:=e.open_target.mem_nhds hx
 have same:k=ᶠ[𝓝 x](F∘(j∘e.symm)):=by
   filter_upwards [xs] with b hb using graph b hb
 have ek:k x=Z (e.symm x):=graph x hx
 have evt:k x∈U:=by rw [ek];exact within_ ey
 have tt:chartB B (k x) (eAxis 0) (eAxis 0)<0:=by rw [ek];exact tim _ ey
 exact ⟨graph x hx,c30rTod6_the_genuine_compact_ADM_residual_supplies_its_regular_future_normal_and_zero_geometric_trace_after_its_actual_local_time_mixing_reread_in_any_positive_metric_units A D s p u C P zero O inside fiber B U bc bd sy F e.symm w β bp x
   ((ers.contDiffAt xs).of_le (by simp)) ((ws.contDiffAt xs).differentiableAt (by simp)) ey evt (iso _ ey) same (target _ evt) tt⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_uncut_compact_ADM_zero_in_any_actual_timelike_receiving_chart_builds_its_own_open_spatial_graph_and_its_real_regular_maximal_future_normal_without_a_second_spatial_inverse
