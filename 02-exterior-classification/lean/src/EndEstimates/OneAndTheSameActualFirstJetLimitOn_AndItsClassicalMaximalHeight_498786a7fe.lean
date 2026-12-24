import C30RTod6OnTheTruePositiveAnnularRoomTheSameCompactJetAndLocalWeakEquationSufficeForFirstHolderBoundsOfTheOriginalGraphItselfWithoutAGlobalExtensionAssumption
import C30RTod6FourTrueHolderSlotsOnTheActualFiniteRimExtractOneMovingPositiveRadiusGraphEventAndItsOwnThreeNonstationarySlopeEntries
import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_LOCAL_NONLINEAR_WEAK_LAW_SURVIVES_THE_SAME_C1_EXHAUSTION_WITH_ITS_FULL_TIME_SOURCE_R3
import TOD4_TOD5_GRAPH_ACTUAL_THE_C1_TILTED_LIMIT_OF_THE_SAME_PHYSICAL_WEAK_LAW_IS_SMOOTH_WITH_ITS_CLASSICAL_EQUATION_R4

namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "J" => ActualGraphFullJet
local notation "QJ" => ActualGraphParameterJet

private theorem tod6_continuous_height_source_is_bounded_on_its_compact_parameter_jet
 (P:Set QJ)(pc:IsCompact P)(h:QJ→ℝ)(hc:ContinuousOn h P):∃C≥0,∀q∈P,|h q|≤C:=by
 classical
 by_cases ne:P.Nonempty
 · obtain ⟨y,hy,top⟩:=pc.exists_isMaxOn ne hc.abs
   exact ⟨|h y|,abs_nonneg _,fun _ m=>top m⟩
 · exact ⟨0,le_rfl,fun _ m=>(ne ⟨_,m⟩).elim⟩

/-- The limit is a weak solution in the very subsequence that converges to
its actual first jet. Joint parameter continuity on the true compact jet
domain replaces a separately assumed uniform convergence of each source
as a function of all possible slopes. -/
private theorem tod6_the_same_joint_parameter_jet_convergence_transports_the_original_local_weak_equation
 (Ω:Opens V)(P:Set QJ)(Pc:IsCompact P)(f:Ix3→QJ→ℝ)(h:QJ→ℝ)
 (fc:∀i,ContinuousOn (f i) P)(hc:ContinuousOn h P)
 (p:ℕ→V→QJ)(p₀:V→QJ)(pm:∀n,MapsTo (p n) Ω P)(pm₀:MapsTo p₀ Ω P)
 (pC:∀n,ContinuousOn (p n) Ω)(lim:∀x∈Ω,Tendsto (fun n=>p n x) atTop (𝓝 (p₀ x)))
 (weak:∀n,∀φ:V→ℝ,SmoothLocalTest Ω φ→(∫x,stationaryGraphWeakIntegrand (fun x i=>f i (p n x)) (fun x=>h (p n x)) φ x)=0):
 ∀φ:V→ℝ,SmoothLocalTest Ω φ→(∫x,stationaryGraphWeakIntegrand (fun x i=>f i (p₀ x)) (fun x=>h (p₀ x)) φ x)=0:=by
 classical
 choose R nonR bound using fun i=>tod6_continuous_height_source_is_bounded_on_its_compact_parameter_jet P Pc (f i) (fc i)
 obtain ⟨t,tn,ht⟩:=tod6_continuous_height_source_is_bounded_on_its_compact_parameter_jet P Pc h hc
 let C:=t+∑i:Ix3,R i
 have rp(i:Ix3):R i≤C:=(Finset.single_le_sum (fun a _=>nonR a) (Finset.mem_univ i)).trans (le_add_of_nonneg_left tn)
 have tp:t≤C:=le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>nonR i))
 have j(x:V)(hx:x∈Ω):Tendsto (fun n=>p n x) atTop (𝓝[P] p₀ x):=
   tendsto_nhdsWithin_iff.mpr ⟨lim x hx,.of_forall (fun n=>pm n hx)⟩
 apply actualGraph_same_local_weak_equation_survives_the_true_exhaustion_flux_and_time_source_limit
   Ω C (tn.trans tp) (fun n x i=>f i (p n x)) (fun n x=>h (p n x)) (fun x i=>f i (p₀ x)) (fun x=>h (p₀ x))
 · intro n i
   exact ((fc i).comp (pC n) (pm n)).aestronglyMeasurable Ω.isOpen.measurableSet
 · intro n
   exact (hc.comp (pC n) (pm n)).aestronglyMeasurable Ω.isOpen.measurableSet
 · intro n x hx i
   exact (bound i _ (pm n hx)).trans (rp i)
 · intro n x hx
   exact (ht _ (pm n hx)).trans tp
 · intro x hx i
   exact ((fc i) (p₀ x) (pm₀ hx)).tendsto.comp (j x hx)
 · intro x hx
   exact (hc (p₀ x) (pm₀ hx)).tendsto.comp (j x hx)
 · exact weak

private theorem tod6_restrict_the_price_to_the_unchanged_inner_set
 {S T:Set V}{f:V→ℝ}{α C:ℝ}(m:T⊆S)(h:ActualGraphLocalScalarHolderBound S α C f):ActualGraphLocalScalarHolderBound T α C f:=
 ⟨fun x hx=>h.1 x (m hx), fun x hx y hy=>h.2 x (m hx) y (m hy)⟩

set_option diagnostics true in
set_option maxHeartbeats 1000000 in
private theorem tod6_the_smooth_compact_parameter_slice_bootstraps_its_one_actual_C1_weak_maximal_height
 (G:ℝ→Cov2)(U:Set (ℝ×E))(O:Opens QJ)
 (gS:∀i j,ContDiffOn ℝ ∞ (fun z:ℝ×E=>G z.1 z.2 i j) U)
 (gN:∀z∈U,(G z.1 z.2).det<0)(gSym:∀z∈U,(G z.1 z.2).transpose=G z.1 z.2)
 (gLor:∀z∈U,∃A:E≃L[ℝ]E,∀v w,actualFillingPair4 (G z.1 z.2) v w=graphMinkowskiPair (A v) (A w))
 (EV:MapsTo actualGraphNativeFullJetParameterEvent O U)
 (pressure:∀p∈O,0<actualGraphNativeFullJetPressure (G p.1) p.2)
 (K:Set J)(kc:IsCompact K)(KO:Icc (0:ℝ) 1 ×ˢ K⊆O)(s₀:ℝ)(s₀p₀:s₀∈Icc (0:ℝ) 1)
 (Ω:Opens V)(w:V→ℝ)(reg:ContDiffOn ℝ 1 w Ω)(maps:MapsTo (actualGraphFullJetDisplay w) Ω K)
 (law:∀φ:V→ℝ,SmoothLocalTest Ω φ→
   (∫y,stationaryGraphWeakIntegrand (fun y i=>actualGraphVerticalFrozenJetFlux (G s₀) i.succ (actualGraphFullJetDisplay w y))
     (fun y=>actualGraphVerticalOriginalLowerSource (G s₀) (actualGraphFullJetDisplay w y)) φ y)=0):
 ContDiffOn ℝ ∞ w Ω ∧ ∀y∈Ω,actualGraphTiltedWrittenJetResidual (fun i=>actualGraphVerticalFrozenJetFlux (G s₀) i.succ) (actualGraphVerticalOriginalLowerSource (G s₀))
      (actualGraphFullJetDisplay w y) (graphCoreHessian w y)=0:=by
 have raw:=actualGraph_one_joint_original_metric_family_pays_all_true_tilted_flux_partials_and_its_same_height_source G U O gS gN EV pressure
 let f:Ix3→QJ→ℝ:=fun i q=>actualGraphVerticalFrozenJetFlux (G q.1) i.succ q.2
 let h:QJ→ℝ:=fun q=>actualGraphVerticalOriginalLowerSource (G q.1) q.2
 have Cᵢ(i:Ix3):ContDiffOn ℝ ∞ (f i) O:=raw.1 i.succ
 have Cₕ:ContDiffOn ℝ ∞ h O:=raw.2.1
 obtain ⟨W,e,ep,KW,inside,_,positive⟩:=actualGraph_the_true_lorentz_parameter_chamber_pays_one_buffered_uniform_ellipticity_for_its_own_tilted_graphs
    G U O gS gN gSym gLor EV pressure (Icc (0:ℝ) 1) isCompact_Icc K kc KO s₀ s₀p₀
 have proj:ContDiff ℝ ∞ (fun q:J=>(s₀,q)):=contDiff_const.prodMk contDiff_id
 let F₀:Ix3→J→ℝ:=fun i q=>f i (s₀,q)
 let H₀:J→ℝ:=fun q=>h (s₀,q)
 have fW(i:Ix3):ContDiffOn ℝ ∞ (F₀ i) W:=by
   change ContDiffOn ℝ ∞ (f i ∘ (fun q:J=>(s₀,q))) W
   exact (Cᵢ i).comp proj.contDiffOn inside
 have hW:ContDiffOn ℝ ∞ H₀ W:=by
   change ContDiffOn ℝ ∞ (h ∘ (fun q:J=>(s₀,q))) W
   exact Cₕ.comp proj.contDiffOn inside
 have el(q:J)(hq:q∈W)(v:V):e*‖v‖^2≤∑ i:Ix3,(∑j:Ix3,fderiv ℝ (F₀ i) q (0,0,endUnitAxis j)*v j)*v i:=(positive q hq).2 v
 have sy(q:J)(hq:q∈W)(i j:Ix3):fderiv ℝ (F₀ i) q (0,0,endUnitAxis j)=fderiv ℝ (F₀ j) q (0,0,endUnitAxis i):=(positive q hq).1 i j
 change ContDiffOn ℝ ∞ w Ω ∧ ∀y∈Ω,actualGraphTiltedWrittenJetResidual F₀ H₀ (actualGraphFullJetDisplay w y) (graphCoreHessian w y)=0
 exact actualGraph_same_admissible_C1_weak_tilted_limit_is_smooth_and_keeps_the_actual_classical_equation
    Ω W W.isOpen w reg F₀ H₀ fW hW (fun _ hy=>KW (maps hy)) e ep el sy law

set_option diagnostics true in
set_option maxHeartbeats 1000000 in
/-- Start with the genuine weak equation on one real buffered annulus, and
choose the parameter, the angular event and the regular graph together.
Their very same limit is a smooth maximal graph for the limiting physical
coefficient family: no second subsequence, independent limiting PDE, or
change to a stationary (source-free) operator enters. -/
theorem c30rTod6_filling_graphs_on_the_true_positive_comparison_rim_give_one_smooth_maximal_limit_with_the_original_height_source_the_same_moving_event_and_its_three_convergent_slopes
 (G:ℝ→Cov2)(U:Set (ℝ×E))(O:Opens QJ)
 (gS:∀i j,ContDiffOn ℝ ∞ (fun z:ℝ×E=>G z.1 z.2 i j) U)
 (gN:∀z∈U,(G z.1 z.2).det<0)(gSym:∀z∈U,(G z.1 z.2).transpose=G z.1 z.2)
 (gLor:∀z∈U,∃A:E≃L[ℝ]E,∀v w,actualFillingPair4 (G z.1 z.2) v w=graphMinkowskiPair (A v) (A w))
 (EV:MapsTo actualGraphNativeFullJetParameterEvent O U)
 (pressure:∀p∈O,0<actualGraphNativeFullJetPressure (G p.1) p.2)
 (K:Set J)(kc:IsCompact K)(kv:Convex ℝ K)(KO:Icc (0:ℝ) 1 ×ˢ K⊆O)
 (δ:ℝ)(dn:0≤δ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (z:V)(R d:ℝ)(rp:0<R)(r1:R≤1)(hd:3*R<d)(x:ℕ→V)(xp:∀n,x n∈closedBall z (R/8))
 (uc:∀n,ContDiffOn ℝ 1 (u n) (ball z d))(inK:∀n,MapsTo (actualGraphFullJetDisplay (u n)) (ball z d) K)
 (weak:∀n (φ:V→ℝ),ContDiff ℝ ∞ φ→tsupport φ⊆ball z d→
   (∫y,stationaryGraphWeakIntegrand
    (fun y i=>actualGraphVerticalFrozenJetFlux (G (s n)) i.succ (actualGraphFullJetDisplay (u n) y))
    (fun y=>actualGraphVerticalOriginalLowerSource (G (s n)) (actualGraphFullJetDisplay (u n) y)) φ y)=0):
 let S:=closedBall z (R/4)
 let Ω:Opens V:=⟨interior S,isOpen_interior⟩
 ∃(r:ℕ→ℕ)(s₀:ℝ)(x₀:V)(w:V→ℝ),StrictMono r ∧ s₀∈Icc δ 1 ∧ x₀∈closedBall z (R/8) ∧
 ContDiffOn ℝ ∞ w Ω ∧ Tendsto (fun n=>s (r n)) atTop (𝓝 s₀) ∧
 Tendsto (fun n=>x (r n)) atTop (𝓝 x₀) ∧
 Tendsto (fun n=>actualAxisRepack.symm (u (r n) (x (r n)),x (r n))) atTop (𝓝 (actualAxisRepack.symm (w x₀,x₀))) ∧
 (∀i,Tendsto (fun n=>actualGraphVerticalPhysicalSlope (u (r n)) (actualAxisRepack.symm (u (r n) (x (r n)),x (r n))) i)
      atTop (𝓝 (actualGraphVerticalPhysicalSlope w (actualAxisRepack.symm (w x₀,x₀)) i))) ∧
 (∀y∈Ω,Tendsto (fun n=>actualGraphFullJetDisplay (u (r n)) y) atTop (𝓝 (actualGraphFullJetDisplay w y))) ∧
 (∀φ:V→ℝ,SmoothLocalTest Ω φ→
    (∫y,stationaryGraphWeakIntegrand (fun y i=>actualGraphVerticalFrozenJetFlux (G s₀) i.succ (actualGraphFullJetDisplay w y))
      (fun y=>actualGraphVerticalOriginalLowerSource (G s₀) (actualGraphFullJetDisplay w y)) φ y)=0) ∧
 ∀y∈Ω,actualGraphTiltedWrittenJetResidual (fun i=>actualGraphVerticalFrozenJetFlux (G s₀) i.succ) (actualGraphVerticalOriginalLowerSource (G s₀))
         (actualGraphFullJetDisplay w y) (graphCoreHessian w y)=0:=by
 intro S Ω
 have sp₀(n:ℕ):s n∈Icc (0:ℝ) 1:=⟨dn.trans (sp n).1,(sp n).2⟩
 obtain ⟨α,C,ap,al,Cp,HB⟩:=c30rTod6_the_local_positive_physical_weak_graph_and_its_actual_compact_jet_pay_the_four_Holder_bounds_of_that_very_height_and_slope_without_any_global_extension
   G U O gS gN gSym gLor EV pressure K kc kv KO s sp₀ u z R d rp r1 hd uc inK weak
 have smaller:S⊆ball z (R/2):=closedBall_subset_ball (by linarith only [rp])
 have outer:ball z (R/2)⊆ball z d:=ball_subset_ball (by linarith only [rp,hd])
 have inner:closedBall z (R/8)⊆interior S:=(closedBall_subset_ball (by linarith only [rp]:R/8<R/4)).trans (interior_maximal ball_subset_closedBall isOpen_ball)
 let V₀:Opens V:=⟨ball z d,isOpen_ball⟩
 obtain ⟨r,s₀,x₀,w,rr,s₀p,x₀p,reg,sc,xc,zc,slopes,jc⟩:=
    c30rTod6_one_sequence_of_true_finite_fixed_radius_samples_has_a_common_convergent_parameter_regular_graph_event_and_all_three_actual_slopes_from_just_four_Holder_slots
     S (closedBall z (R/8)) (isCompact_closedBall _ _) (isCompact_closedBall _ _) inner V₀ (smaller.trans outer)
     δ α C ap Cp s sp x xp u uc (fun n=>tod6_restrict_the_price_to_the_unchanged_inner_set smaller (HB n).1)
       (fun n i=>tod6_restrict_the_price_to_the_unchanged_inner_set smaller ((HB n).2 i))
 have s₀p₀:s₀∈Icc (0:ℝ) 1:=⟨dn.trans s₀p.1,s₀p.2⟩
 let T:Set QJ:=Icc (0:ℝ) 1 ×ˢ K
 let f:Ix3→QJ→ℝ:=fun i q=>actualGraphVerticalFrozenJetFlux (G q.1) i.succ q.2
 let h:QJ→ℝ:=fun q=>actualGraphVerticalOriginalLowerSource (G q.1) q.2
 have raw:=actualGraph_one_joint_original_metric_family_pays_all_true_tilted_flux_partials_and_its_same_height_source G U O gS gN EV pressure
 have Cᵢ(i:Ix3):ContDiffOn ℝ ∞ (f i) O:=raw.1 i.succ
 have Cₕ:ContDiffOn ℝ ∞ h O:=raw.2.1
 have sub: (Ω:Set V)⊆ball z d:=interior_subset.trans (smaller.trans outer)
 let p:=fun (n:ℕ)(y:V)=>(s (r n),actualGraphFullJetDisplay (u (r n)) y)
 let p₀:=fun y:V=>(s₀,actualGraphFullJetDisplay w y)
 have pc(n:ℕ):ContinuousOn (p n) Ω:=by
   have cu : ContDiffOn ℝ 1 (u (r n)) (V₀:Set V) := uc (r n)
   have jetC : ContDiffOn ℝ 0 (actualGraphFullJetDisplay (u (r n))) (V₀:Set V) :=
      actualGraph_full_jet_local_regular V₀ V₀.isOpen (u (r n)) 0 (by simpa only [zero_add] using cu)
   exact continuousOn_const.prodMk (jetC.continuousOn.mono sub)
 have pm(n:ℕ):MapsTo (p n) Ω T:=fun _ hy=>⟨sp₀ _,inK (r n) (sub hy)⟩
 have cv(y:V)(hy:y∈Ω):Tendsto (fun n=>p n y) atTop (𝓝 (p₀ y)):=sc.prodMk_nhds (jc y hy)
 have Tc:IsCompact T:=isCompact_Icc.prod kc
 have pm₀:MapsTo p₀ Ω T:=fun y hy=>Tc.isClosed.mem_of_tendsto (cv y hy) (.of_forall (fun n=>pm n hy))
 have law : ∀φ:V→ℝ,SmoothLocalTest Ω φ→(∫y,stationaryGraphWeakIntegrand (fun y i=>f i (p₀ y)) (fun y=>h (p₀ y)) φ y)=0 :=
    tod6_the_same_joint_parameter_jet_convergence_transports_the_original_local_weak_equation Ω T Tc f h
    (fun i=>(Cᵢ i).continuousOn.mono KO) (Cₕ.continuousOn.mono KO) p p₀ pm pm₀ pc cv
    (fun n φ test=>weak (r n) φ test.1 (test.2.2.trans sub))
 have solved:=tod6_the_smooth_compact_parameter_slice_bootstraps_its_one_actual_C1_weak_maximal_height
   G U O gS gN gSym gLor EV pressure K kc KO s₀ s₀p₀ Ω w reg (fun _ hy=>(pm₀ hy).2) law
 exact ⟨r,s₀,x₀,w,rr,s₀p,x₀p,solved.1,sc,xc,zc,slopes,jc,law,solved.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_filling_graphs_on_the_true_positive_comparison_rim_give_one_smooth_maximal_limit_with_the_original_height_source_the_same_moving_event_and_its_three_convergent_slopes
