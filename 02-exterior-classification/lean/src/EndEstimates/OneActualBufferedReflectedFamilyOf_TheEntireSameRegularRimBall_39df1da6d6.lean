import C30RTod6EveryMeasuredFiniteComparisonHalfGraphIsSmoothOnTheEntireSameFixedSignedBallEvenWhenIndividualLocalSmoothnessRadiiShrinkFromOneLimitToTheNext
import C30RTod6TheObservedSlopeAndPressureOnARealMovingFiniteBoxProduceTheirOwnCommonCompactConvexJetRoomAndTheFourHolderPricesNearAnyPhysicalParameter

namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "J" => ActualGraphFullJet
local notation "QJ" => ActualGraphParameterJet

/-- The physical input on the actual regular half graph of a comparison
limit. No reflected PDE, Holder modulus, uniform local regularity radius,
or compact convex set of slopes is an input. -/
structure C30RTod6ActualFiniteComparisonHalfGraph (G:ℝ→Cov2)(U:Set (ℝ×E))
 (z:V)(d m M:ℝ)(L:NNReal) where
 s : ℝ
 b : V→ℝ
 refl : actualGraphFaceMetricPull (G s)=G s
 trace : ∀x:V,x 0=0→b x=0
 posSmooth : ContDiffOn ℝ ∞ b (ball z d∩actualGraphFaceHalf)
 plane : ∀x∈ball z (d/4),x 0=0→(s,actualAxisRepack.symm (0,x))∈U ∧ G s (actualAxisRepack.symm (0,x)) 0 0<0
 lips : LipschitzOnWith L (actualGraphOddExtension b) (closedBall z d)
 event : ∀x∈ball z d,(s,actualGraphFaceJetSpacetime (actualGraphOddJet b x))∈U
 price : ∀x∈closedBall z (d/2),‖(actualGraphFullJetDisplay (actualGraphOddExtension b) x).2.2‖≤M ∧
   m≤actualGraphNativeFullJetPressure (G s) (actualGraphFullJetDisplay (actualGraphOddExtension b) x)
 half : ∀φ:V→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆ball z d∩actualGraphFaceHalf→
   (∫x,stationaryGraphWeakIntegrand (fun x i=>actualGraphVerticalFrozenJetFlux (G s) i.succ (actualGraphFullJetDisplay b x))
       (actualGraphVerticalOriginalLowerSource (G s)∘actualGraphFullJetDisplay b) φ x)=0

private theorem tod6_section_of_a_smooth_scalar_on_an_actual_open_parameter_jet_room
 (f:QJ→ℝ)(O:Set QJ)(s:ℝ)(h:ContDiffOn ℝ ∞ f O):
 ContDiffOn ℝ ∞ (fun j:J=>f (s,j)) ((fun j:J=>(s,j)) ⁻¹' O):=by
 let F:J→QJ:=fun j=>(s,j)
 have cF:ContDiff ℝ ∞ F:=contDiff_const.prodMk contDiff_id
 have into:MapsTo F (F ⁻¹' O) O:=fun _ hx=>hx
 exact h.comp cF.contDiffOn into

private theorem tod6_the_same_joint_chamber_gives_each_actual_odd_graph_all_compact_tests_on_one_fixed_smaller_signed_ball
 (G:ℝ→Cov2)(U:Set (ℝ×E))(Uo:IsOpen U)(gd:∀q∈U,(G q.1 q.2).det<0)
 (z:V)(z0:z 0=0)(d m M:ℝ)(L:NNReal)(a:C30RTod6ActualFiniteComparisonHalfGraph G U z d m M L)
 (K:Set J)(kc:IsCompact K)(O:Opens QJ)
 (FC:∀i:Ix4,ContDiffOn ℝ ∞ (fun q:QJ=>actualGraphVerticalFrozenJetFlux (G q.1) i q.2) O)
 (SC:ContDiffOn ℝ ∞ (fun q:QJ=>actualGraphVerticalOriginalLowerSource (G q.1) q.2) O)
 (fiber:∀v∈K,(a.s,v)∈O)(t:ℝ)(tp:0<t)(td:t≤d)
 (jk:∀x∈ball z t,actualGraphFullJetDisplay (actualGraphOddExtension a.b) x∈K):
 ∀φ:V→ℝ,ContDiff ℝ ∞ φ→tsupport φ⊆ball z (t/2)→
 (∫x,stationaryGraphWeakIntegrand (fun x i=>actualGraphVerticalFrozenJetFlux (G a.s) i.succ (actualGraphFullJetDisplay (actualGraphOddExtension a.b) x))
       (fun x=>actualGraphVerticalOriginalLowerSource (G a.s) (actualGraphFullJetDisplay (actualGraphOddExtension a.b) x)) φ x)=0:=by
 let F:=fun x:J=>(a.s,x)
 have fc:ContDiff ℝ ∞ F:=contDiff_const.prodMk contDiff_id
 let P:Opens J:=⟨F ⁻¹' (O:Set QJ),O.isOpen.preimage fc.continuous⟩
 have fp(i:Ix4):ContDiffOn ℝ ∞ (actualGraphVerticalFrozenJetFlux (G a.s) i) P:=by
   let g:QJ→ℝ:=fun q=>actualGraphVerticalFrozenJetFlux (G q.1) i q.2
   change ContDiffOn ℝ ∞ (fun x:J=>g (a.s,x)) (F ⁻¹' (O:Set QJ))
   exact tod6_section_of_a_smooth_scalar_on_an_actual_open_parameter_jet_room g O a.s (FC i)
 have sp:ContDiffOn ℝ ∞ (actualGraphVerticalOriginalLowerSource (G a.s)) P:=by
   let g:QJ→ℝ:=fun q=>actualGraphVerticalOriginalLowerSource (G q.1) q.2
   change ContDiffOn ℝ ∞ (fun x:J=>g (a.s,x)) (F ⁻¹' (O:Set QJ))
   exact tod6_section_of_a_smooth_scalar_on_an_actual_open_parameter_jet_room g O a.s SC
 let B:=ball z t
 let C:=closedBall z (t/2)
 let R:=actualGraphFaceReflect
 have zR:R z=z:=actualGraphFaceReflect_fixes_plane z z0
 have dr(x:V):dist (R x) z=dist x z:=by
   calc _=dist (R x) (R z):=congrArg (dist (R x)) zR.symm
        _=_:=R.isometry.dist_eq x z
 have rb:MapsTo R B B:=fun x h=>mem_ball.mpr ((dr x).symm ▸ mem_ball.mp h)
 have rc:MapsTo R C C:=fun x h=>mem_closedBall.mpr ((dr x).symm ▸ mem_closedBall.mp h)
 have cb:C⊆B:=closedBall_subset_ball (half_lt_self tp)
 have bd:B⊆ball z d:=ball_subset_ball td
 have bs:ContDiffOn ℝ ∞ a.b (B∩actualGraphFaceHalf):=a.posSmooth.mono (fun _ h=>⟨bd h.1,h.2⟩)
 have po:IsOpen actualGraphFaceHalf:=isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0)
 have df(x:V)(hx:x∈B)(pos:0<x 0):DifferentiableAt ℝ a.b x:=(bs.contDiffAt ((isOpen_ball.inter po).mem_nhds ⟨hx,pos⟩)).differentiableAt (by simp)
 have sub:K⊆P:=fun _ h=>fiber _ h
 have kb(x:V)(hx:x∈B):actualGraphOddJet a.b x∈K:=by
   rw [c30rTod5_the_literal_odd_written_jet_is_the_actual_full_first_jet_of_its_own_reflected_height]
   exact jk x hx
 obtain ⟨fcont,scont,fd,C₀,cp,bf,bb⟩:=c30rTod5_the_same_positive_physical_half_and_its_measured_native_jet_chamber_supply_all_flux_and_time_source_prices_for_weak_reflection
   (G a.s) B isOpen_ball rb a.b bs K P kc sub kb fp sp
 have ev:Continuous actualGraphFaceJetSpacetime:=actualAxisRepack.symm.continuous.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
 have gev:Continuous (fun v:J=>(a.s,actualGraphFaceJetSpacetime v)):=continuous_const.prodMk ev
 have mets(x:V)(hx:x∈B)(hn:x 0≠0):
   let j:=actualGraphOddJet a.b x
   (∀ᶠ l in 𝓝 j,IsUnit (G a.s (actualGraphFaceJetSpacetime l)).det ∧
       actualGraphFaceMetricPull (G a.s) (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect l))=G a.s (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect l))) ∧
      ∀i:Ix4,DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux (G a.s) i) j ∧
        DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux (G a.s) i) (actualGraphFaceJetReflect j):=by
   intro j
   have nb:∀ᶠ v in 𝓝 j,(a.s,actualGraphFaceJetSpacetime v)∈U:=gev.continuousAt (Uo.mem_nhds (a.event x (bd hx)))
   have same:=c30rTod5_the_actual_odd_first_jet_reads_both_true_open_halves_without_a_global_half_graph_derivative
     a.b a.trace x hn (fun y hy pos=>df y (hy.elim (fun h=>h.symm ▸ hx) (fun h=>h.symm ▸ rb hx)) pos)
   refine ⟨nb.mono (fun l hl=>⟨isUnit_iff_ne_zero.mpr (gd _ hl).ne,congrFun a.refl _⟩),fun i=>⟨fd x hx i,?_⟩⟩
   change DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux (G a.s) i) (actualGraphFaceJetReflect (actualGraphOddJet a.b x))
   rw [←same];exact fd (R x) (rb hx) i
 obtain ⟨_,_,full⟩:=c30rTod5_the_same_true_finite_odd_extension_has_its_original_full_signed_weak_equation_and_all_local_integrable_fluxes
   (G a.s) B C isOpen_ball (isCompact_closedBall _ _) cb rb rc a.b a.trace df mets C₀ cp
   (fun i=>fcont i.succ) scont (fun i y hy _=>bf i.succ y (cb hy)) (fun y hy _=>bb y (cb hy))
   (fun φ hφ kφ tφ=>a.half φ hφ kφ (tφ.trans (fun _ h=>⟨bd h.1,h.2⟩)))
 exact fun φ cφ tt=>full φ cφ (tt.trans ball_subset_closedBall)

private theorem tod6_central_regular_seam_physical_parameter_restriction
 (c r:ℝ)(rp:0<r):
 (∀a∈Icc (0:ℝ) 1,c30rTod6PhysicalParameterOnItsOwnClosedBall c r a∈closedBall c r) ∧
 (∀q∈closedBall c r,c30rTod6UnitReadingOfTheSamePhysicalParameter c r q∈Icc (0:ℝ) 1) ∧
 ∀q,c30rTod6PhysicalParameterOnItsOwnClosedBall c r (c30rTod6UnitReadingOfTheSamePhysicalParameter c r q)=q:=by
 have two:0<2*r:=by positivity
 constructor
 · intro a ha
   rw [mem_closedBall,Real.dist_eq,abs_le];unfold c30rTod6PhysicalParameterOnItsOwnClosedBall
   exact ⟨by nlinarith only [mul_nonneg rp.le ha.1],by nlinarith only [mul_nonneg rp.le (sub_nonneg.mpr ha.2)]⟩
 constructor
 · intro q hq
   rw [mem_closedBall,Real.dist_eq,abs_le] at hq
   exact ⟨div_nonneg (by linarith only [hq.1]) two.le,(div_le_iff₀ two).mpr (by linarith only [hq.2])⟩
 · intro q
   unfold c30rTod6PhysicalParameterOnItsOwnClosedBall c30rTod6UnitReadingOfTheSamePhysicalParameter
   field_simp [rp.ne'];ring

private theorem tod6_all_indices_use_the_same_affinely_restricted_transverse_parameter_and_their_same_signed_physical_scalar_equation
 {I:Type*}(G:ℝ→Cov2)(U:Set (ℝ×E))(O:Opens QJ)
 (gS:∀i j,ContDiffOn ℝ ∞ (fun z:ℝ×E=>G z.1 z.2 i j) U)
 (gN:∀z∈U,(G z.1 z.2).det<0)(gSym:∀z∈U,(G z.1 z.2).transpose=G z.1 z.2)
 (gLor:∀z∈U,∃A:E≃L[ℝ]E,∀v w,actualFillingPair4 (G z.1 z.2) v w=graphMinkowskiPair (A v) (A w))
 (EV:MapsTo actualGraphNativeFullJetParameterEvent O U)(pressure:∀q∈O,0<actualGraphNativeFullJetPressure (G q.1) q.2)
 (c r:ℝ)(rp:0<r)(K:Set J)(kc:IsCompact K)(kv:Convex ℝ K)(KO:closedBall c r ×ˢ K⊆O)
 (s:I→ℝ)(sp:∀a,s a∈closedBall c r)(u:I→V→ℝ)(z:V)(R d:ℝ)(rad:0<R)(r1:R≤1)(hd:3*R<d)
 (uc:∀a,ContDiffOn ℝ 1 (u a) (ball z d))(inK:∀a,MapsTo (actualGraphFullJetDisplay (u a)) (ball z d) K)
 (weak:∀a (φ:V→ℝ),ContDiff ℝ ∞ φ→tsupport φ⊆ball z d→
   (∫x,stationaryGraphWeakIntegrand
    (fun x i=>actualGraphVerticalFrozenJetFlux (G (s a)) i.succ (actualGraphFullJetDisplay (u a) x))
    (fun x=>actualGraphVerticalOriginalLowerSource (G (s a)) (actualGraphFullJetDisplay (u a) x)) φ x)=0):
 ∃α C:ℝ,0<α ∧ α<1 ∧ 0≤C ∧ ∀a,ActualGraphLocalScalarHolderBound (ball z (R/2)) α C (u a) ∧
    ∀i:Ix3,ActualGraphLocalScalarHolderBound (ball z (R/2)) α C (chartDirectional (endUnitAxis i) (u a)):=by
 let τ:=c30rTod6PhysicalParameterOnItsOwnClosedBall c r
 let t:=fun a:I=>c30rTod6UnitReadingOfTheSamePhysicalParameter c r (s a)
 let zE:ℝ×E→ℝ×E:=fun b=>(τ b.1,b.2)
 let zJ:QJ→QJ:=fun b=>(τ b.1,b.2)
 have hτ:ContDiff ℝ ∞ τ:=by
   unfold τ c30rTod6PhysicalParameterOnItsOwnClosedBall; fun_prop
 have hE:ContDiff ℝ ∞ zE:=(hτ.comp contDiff_fst).prodMk contDiff_snd
 have hJ:Continuous zJ:=(hτ.continuous.comp continuous_fst).prodMk continuous_snd
 let W:=zE ⁻¹' U
 let P:Opens QJ:=⟨zJ ⁻¹' (O:Set QJ),O.isOpen.preimage hJ⟩
 let B:ℝ→Cov2:=fun a=>G (τ a)
 obtain ⟨into,outof,exact₀⟩:=tod6_central_regular_seam_physical_parameter_restriction c r rp
 have cross:Icc (0:ℝ) 1 ×ˢ K⊆P:=fun b hb=>KO ⟨into b.1 hb.1,hb.2⟩
 have fE:MapsTo actualGraphNativeFullJetParameterEvent P W:=fun q hq=>EV hq
 have sc(a:I):B (t a)=G (s a):=congrArg G (exact₀ _)
 have smooth(i j:Ix4):ContDiffOn ℝ ∞ (fun b:ℝ×E=>B b.1 b.2 i j) W:=by
   change ContDiffOn ℝ ∞ ((fun b:ℝ×E=>G b.1 b.2 i j)∘zE) W
   exact (gS i j).comp hE.contDiffOn (fun _ hy=>hy)
 apply c30rTod6_the_local_positive_physical_weak_graph_and_its_actual_compact_jet_pay_the_four_Holder_bounds_of_that_very_height_and_slope_without_any_global_extension
   B W P smooth (fun b hb=>gN (zE b) hb) (fun b hb=>gSym (zE b) hb) (fun b hb=>gLor (zE b) hb)
   fE (fun q hq=>pressure (zJ q) hq) K kc kv cross t (fun a=>outof _ (sp a)) u z R d rad r1 hd uc inK
 intro a φ cφ hφ;rw [sc];exact weak a φ cφ hφ


/-- All punctured comparison limits in the actual regular angular room have
one signed C¹,α price and one original radius, with no choice of individual
weak test, ellipticity invariant or individual regularity radius in the
hypotheses. The index type can be the set of all physical limits in the
chosen parameter window. The estimate includes the original three slopes. -/
theorem c30rTod6_all_actual_finite_comparison_limits_in_one_parameter_window_have_one_Holder_price_for_their_three_true_derivatives_across_the_same_regular_seam
 {I:Type*}(G:ℝ→Cov2)(U:Set (ℝ×E))(Uo:IsOpen U)
 (gS:∀i j,ContDiffOn ℝ ∞ (fun q:ℝ×E=>G q.1 q.2 i j) U)
 (gN:∀q∈U,(G q.1 q.2).det<0)(gY:∀q∈U,(G q.1 q.2).transpose=G q.1 q.2)
 (gL:∀q∈U,∃A:E≃L[ℝ]E,∀v w,actualFillingPair4 (G q.1 q.2) v w=graphMinkowskiPair (A v) (A w))
 (c:ℝ)(z:V)(z0:z 0=0)(event:(c,actualAxisRepack.symm (0,z))∈U)
 (time:G c (actualAxisRepack.symm (0,z)) 0 0<0)(d m M:ℝ)(dp:0<d)(mp:0<m)(L:NNReal):
 ∃r>0,∃R>0,∀a:I→C30RTod6ActualFiniteComparisonHalfGraph G U z d m M L,
 (∀i,(a i).s∈closedBall c r)→∃α C:ℝ,0<α ∧ α<1 ∧ 0≤C ∧
 ∀i,ActualGraphLocalScalarHolderBound (ball z R) α C (actualGraphOddExtension (a i).b) ∧
  ∀k:Ix3,ActualGraphLocalScalarHolderBound (ball z R) α C (chartDirectional (endUnitAxis k) (actualGraphOddExtension (a i).b)):=by
 obtain ⟨coframe,coordinates⟩:=gL _ event
 have screen:=c30rTod6_the_actual_timelike_vertical_in_the_original_lorentz_writer_gives_its_own_inverse_conormal_screen
   (G c (actualAxisRepack.symm (0,z))) (isUnit_iff_ne_zero.mpr (gN _ event).ne) coframe coordinates time
 obtain ⟨r,K,O,rp,kc,kv,ev,pg,ko,_,capture⟩:=actualGraph_one_real_tilted_pressure_margin_pays_one_convex_compact_first_jet_chamber_for_every_nearby_parameter
   G U Uo gS gN c 0 z event (gY _ event) screen m M mp
 have EV:MapsTo actualGraphNativeFullJetParameterEvent O U:=ev
 have PG:∀p∈O,0<actualGraphNativeFullJetPressure (G p.1) p.2:=pg
 obtain ⟨fc,sc,_,_⟩:=actualGraph_one_joint_original_metric_family_pays_all_true_tilted_flux_partials_and_its_same_height_source
   G U O gS gN EV PG
 let t:=min 1 (min (d/8) (r/((L:ℝ)+1)))
 have lp:0<(L:ℝ)+1:=by positivity
 have tp:0<t:=lt_min zero_lt_one (lt_min (by positivity) (div_pos rp lp))
 have t1:t≤1:=min_le_left _ _
 have td:t≤d/8:=(min_le_right _ _).trans (min_le_left _ _)
 have tr:t*((L:ℝ)+1)≤r:=(le_div_iff₀ lp).mp ((min_le_right _ _).trans (min_le_right _ _))
 have tr0:t≤r:=by nlinarith only [tr,mul_nonneg tp.le (NNReal.coe_nonneg L)]
 have small:t≤d:=by linarith only [td,dp]
 have core:ball z (t/2)⊆ball z (d/4):=ball_subset_ball (by linarith only [td,dp])
 refine ⟨r,rp,(t/8)/2,by positivity,?_⟩
 intro a sp
 let w:=fun i:I=>actualGraphOddExtension (a i).b
 have smooth(i:I):ContDiffOn ℝ 1 (w i) (ball z (t/2)):=by
   let W: Set E:= (fun y:E=>((a i).s,y)) ⁻¹' U
   have par:ContDiff ℝ ∞ (fun y:E=>((a i).s,y)):=contDiff_const.prodMk contDiff_id
   have wd:IsOpen W:=Uo.preimage par.continuous
   have jet(k l:Ix4):ContDiffOn ℝ ∞ (fun y=>G (a i).s y k l) W:=(gS k l).comp par.contDiffOn (fun _ h=>h)
   have smoothAll:=c30rTod6_each_genuine_finite_comparison_half_graph_is_smooth_on_the_same_entire_signed_spatial_ball_from_its_positive_weak_law_and_measured_jet
     (G (a i).s) W wd jet (fun y hy=>gN ((a i).s,y) hy) (fun y hy=>gY ((a i).s,y) hy) (fun y hy=>gL ((a i).s,y) hy)
     (a i).refl (a i).b z z0 (a i).trace d m M dp mp L (a i).posSmooth (a i).plane (a i).lips (a i).event (a i).price (a i).half
   exact (smoothAll.mono core).of_le (by simp)
 have inK(i:I)(y:V)(hy:y∈ball z t):actualGraphFullJetDisplay (w i) y∈K:=by
   have dst:dist y z<t:=mem_ball.mp hy
   have dc: y∈closedBall z d:=mem_closedBall.mpr (dst.le.trans small)
   have dc':y∈closedBall z (d/2):=mem_closedBall.mpr (by linarith only [dst,td,dp])
   have hz:w i z=0:=by simp [w,actualGraphOddExtension,z0,(a i).trace z z0]
   have hv:dist (w i y) 0≤(L:ℝ)*dist y z:=by
     rw [←hz];exact (a i).lips.dist_le_mul y dc z (mem_closedBall_self dp.le)
   have hv':w i y∈closedBall 0 r:=mem_closedBall.mpr (hv.trans
     ((mul_le_mul_of_nonneg_left dst.le (NNReal.coe_nonneg L)).trans (by nlinarith only [tr,tp])))
   obtain ⟨nr,pr⟩:=(a i).price y dc'
   exact capture (a i).s (sp i) y (mem_closedBall.mpr (dst.le.trans tr0)) (w i y) hv' (actualGraphFullJetDisplay (w i) y).2.2
     (by simpa only [mem_closedBall,dist_zero_right] using nr) pr
 have weak(i:I):∀φ:V→ℝ,ContDiff ℝ ∞ φ→tsupport φ⊆ball z (t/2)→
     (∫x,stationaryGraphWeakIntegrand (fun x j=>actualGraphVerticalFrozenJetFlux (G (a i).s) j.succ (actualGraphFullJetDisplay (w i) x))
       (fun x=>actualGraphVerticalOriginalLowerSource (G (a i).s) (actualGraphFullJetDisplay (w i) x)) φ x)=0:=
   tod6_the_same_joint_chamber_gives_each_actual_odd_graph_all_compact_tests_on_one_fixed_smaller_signed_ball
     G U Uo gN z z0 d m M L (a i) K kc O fc sc (fun v hv=>ko ⟨sp i,hv⟩) t tp small (inK i)
 exact tod6_all_indices_use_the_same_affinely_restricted_transverse_parameter_and_their_same_signed_physical_scalar_equation
   G U O gS gN gY gL EV PG c r rp K kc kv ko (fun i:I=>(a i).s) sp w z (t/8) (t/2)
   (by positivity) (by linarith only [t1]) (by linarith only [tp]) smooth
   (fun i y hy=>inK i y (ball_subset_ball (half_le_self tp.le) hy)) weak

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_all_actual_finite_comparison_limits_in_one_parameter_window_have_one_Holder_price_for_their_three_true_derivatives_across_the_same_regular_seam
