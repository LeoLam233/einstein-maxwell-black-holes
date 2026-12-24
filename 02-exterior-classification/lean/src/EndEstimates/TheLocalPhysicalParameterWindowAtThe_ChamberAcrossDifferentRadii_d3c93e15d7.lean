import C30RTod6TheActualTimelikeVerticalReaderPaysTheInverseSpatialConormalScreenAndItsFourUniformFiniteMaximalJetPricesInTheVerySameLorentzMetric
import C30RTod6TheRecedingPositiveFiniteFillingsHaveOneActualSmoothMaximalGraphOnThePuncturedCollarAndOneCommonParameterAtAllItsAnnuli

namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "J" => ActualGraphFullJet
local notation "QJ" => ActualGraphParameterJet

private theorem tod6_recenter_whole_common_unit_interval_around_the_actual_lorentz_parameter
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


private theorem tod6_the_original_maximal_law_is_the_same_on_a_germ_of_the_material_height
 (G:ℝ→Cov2)(s:ℝ)(h w:V→ℝ)(x:V)(g:h=ᶠ[𝓝 x]w):
 actualGraphFullJetDisplay h x=actualGraphFullJetDisplay w x ∧
 (c30rTod6SameFinitePhysicalMaximalEquation G s w x→c30rTod6SameFinitePhysicalMaximalEquation G s h x):=by
 have J₀:actualGraphFullJetDisplay h x=actualGraphFullJetDisplay w x:=by
   simp only [actualGraphFullJetDisplay,g.self_of_nhds,g.fderiv_eq (𝕜:=ℝ)]
 have HH:graphCoreHessian h x=graphCoreHessian w x:=by
   funext i j
   have ig:graphDir (endUnitAxis j) h=ᶠ[𝓝 x]graphDir (endUnitAxis j) w:=
     (g.fderiv (𝕜:=ℝ)).mono (fun y hy=>congrArg (fun F:V→L[ℝ]ℝ=>F (endUnitAxis j)) hy)
   exact congrArg (fun F:V→L[ℝ]ℝ=>F (endUnitAxis i)) (ig.fderiv_eq (𝕜:=ℝ))
 refine ⟨J₀,?_⟩
 simp only [c30rTod6SameFinitePhysicalMaximalEquation,J₀,HH,imp_self]

private theorem tod6_receding_sequences_on_a_single_parameter_window_recover_the_same_limit_height_and_all_its_jets
 (G:ℝ→Cov2)(U:Set (ℝ×E))(O:Opens QJ)
 (gS:∀i j,ContDiffOn ℝ ∞ (fun z:ℝ×E=>G z.1 z.2 i j) U)
 (gN:∀z∈U,(G z.1 z.2).det<0)(gSym:∀z∈U,(G z.1 z.2).transpose=G z.1 z.2)
 (gLor:∀z∈U,∃A:E≃L[ℝ]E,∀v w,actualFillingPair4 (G z.1 z.2) v w=graphMinkowskiPair (A v) (A w))
 (EV:MapsTo actualGraphNativeFullJetParameterEvent O U)(pressure:∀q∈O,0<actualGraphNativeFullJetPressure (G q.1) q.2)
 (c r:ℝ)(rp:0<r)(K:Set J)(kc:IsCompact K)(kv:Convex ℝ K)(KO:closedBall c r ×ˢ K⊆O)
 (s:ℕ→ℝ)(sp:∀a,s a∈closedBall c r)(cs:Tendsto s atTop (𝓝 c))
 (u:ℕ→V→ℝ)(h:V→ℝ)(z:V)(R d:ℝ)(rad:0<R)(r1:R≤1)(hd:3*R<d)
 (uc:∀a,ContDiffOn ℝ 1 (u a) (ball z d))(inK:∀a,MapsTo (actualGraphFullJetDisplay (u a)) (ball z d) K)
 (lim:∀y∈ball z d,Tendsto (fun n=>u n y) atTop (𝓝 (h y)))
 (weak:∀a (φ:V→ℝ),ContDiff ℝ ∞ φ→tsupport φ⊆ball z d→
   (∫x,stationaryGraphWeakIntegrand
    (fun x i=>actualGraphVerticalFrozenJetFlux (G (s a)) i.succ (actualGraphFullJetDisplay (u a) x))
    (fun x=>actualGraphVerticalOriginalLowerSource (G (s a)) (actualGraphFullJetDisplay (u a) x)) φ x)=0):
 let Ω:=interior (closedBall z (R/4))
 ContDiffOn ℝ ∞ h Ω ∧ (∀y∈Ω,c30rTod6SameFinitePhysicalMaximalEquation G c h y) ∧
 ∃b:ℕ→ℕ,StrictMono b ∧ ∀y∈Ω,Tendsto (fun n=>actualGraphFullJetDisplay (u (b n)) y) atTop (𝓝 (actualGraphFullJetDisplay h y)):=by
 intro Ω
 let τ:=c30rTod6PhysicalParameterOnItsOwnClosedBall c r
 let t:=fun a:ℕ=>c30rTod6UnitReadingOfTheSamePhysicalParameter c r (s a)
 let zE:ℝ×E→ℝ×E:=fun b=>(τ b.1,b.2)
 let zJ:QJ→QJ:=fun b=>(τ b.1,b.2)
 have hτ:ContDiff ℝ ∞ τ:=by
   unfold τ c30rTod6PhysicalParameterOnItsOwnClosedBall; fun_prop
 have hE:ContDiff ℝ ∞ zE:=(hτ.comp contDiff_fst).prodMk contDiff_snd
 have hJ:Continuous zJ:=(hτ.continuous.comp continuous_fst).prodMk continuous_snd
 let W:=zE ⁻¹' U
 let P:Opens QJ:=⟨zJ ⁻¹' (O:Set QJ),O.isOpen.preimage hJ⟩
 let B:ℝ→Cov2:=fun a=>G (τ a)
 obtain ⟨into,outof,exact₀⟩:=tod6_recenter_whole_common_unit_interval_around_the_actual_lorentz_parameter c r rp
 have cross:Icc (0:ℝ) 1 ×ˢ K⊆P:=fun b hb=>KO ⟨into b.1 hb.1,hb.2⟩
 have fE:MapsTo actualGraphNativeFullJetParameterEvent P W:=fun q hq=>EV hq
 have sc(a:ℕ):B (t a)=G (s a):=congrArg G (exact₀ _)
 have smooth(i j:Ix4):ContDiffOn ℝ ∞ (fun b:ℝ×E=>B b.1 b.2 i j) W:=by
   change ContDiffOn ℝ ∞ ((fun b:ℝ×E=>G b.1 b.2 i j)∘zE) W
   exact (gS i j).comp hE.contDiffOn (fun _ hy=>hy)
 have weakB(n:ℕ)(φ:V→ℝ)(cφ:ContDiff ℝ ∞ φ)(loc:tsupport φ⊆ball z d):
   (∫y,stationaryGraphWeakIntegrand
    (fun y i=>actualGraphVerticalFrozenJetFlux (B (t n)) i.succ (actualGraphFullJetDisplay (u n) y))
    (fun y=>actualGraphVerticalOriginalLowerSource (B (t n)) (actualGraphFullJetDisplay (u n) y)) φ y)=0:=by
   rw [sc];exact weak n φ cφ loc
 have center(n:ℕ):z∈closedBall z (R/8):=mem_closedBall_self (by linarith only [rad])
 obtain ⟨b,a,_,w,hb,_,_,reg,ac,_,_,_,jets,_,law⟩:=
   c30rTod6_filling_graphs_on_the_true_positive_comparison_rim_give_one_smooth_maximal_limit_with_the_original_height_source_the_same_moving_event_and_its_three_convergent_slopes
   B W P smooth (fun y hy=>gN (zE y) hy) (fun y hy=>gSym (zE y) hy) (fun y hy=>gLor (zE y) hy)
   fE (fun q hq=>pressure (zJ q) hq) K kc kv cross 0 le_rfl t (fun n=>outof _ (sp n)) u z R d rad r1 hd (fun _=>z) center uc inK weakB
 have τc:τ a=c:=by
   have eqs:Tendsto (fun n=>τ (t (b n))) atTop (𝓝 c):=by
     simpa only [Function.comp_def,t,τ,exact₀] using cs.comp hb.tendsto_atTop
   exact tendsto_nhds_unique (hτ.continuous.continuousAt.tendsto.comp ac) eqs
 have met:B a=G c:=congrArg G τc
 have room:Ω⊆ball z d:=interior_subset.trans (closedBall_subset_ball (by linarith only [hd,rad]))
 have atx(y:V)(hy:y∈Ω):h y=w y:=tendsto_nhds_unique ((lim y (room hy)).comp hb.tendsto_atTop) ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp (jets y hy))
 have germ(y:V)(hy:y∈Ω):h=ᶠ[𝓝 y]w:=(isOpen_interior.eventually_mem hy).mono (fun p hp=>atx p hp)
 refine ⟨reg.congr (fun y hy=>atx y hy),?_,b,hb,?_⟩
 · intro y hy
   apply (tod6_the_original_maximal_law_is_the_same_on_a_germ_of_the_material_height G c h w y (germ y hy)).2
   simpa only [c30rTod6SameFinitePhysicalMaximalEquation,met] using law y hy
 · intro y hy
   rw [(tod6_the_original_maximal_law_is_the_same_on_a_germ_of_the_material_height G c h w y (germ y hy)).1]
   exact jets y hy

/-- All small annuli may have different central parameter and height widths.
Their observer is the same h: the original physical receding u_n already
converge to h in height; any extracted classical solution therefore has
the very same germ. The required true convex chamber is produced inside
this proof from the observed pressure and the actual vertical causal sign. -/
theorem c30rTod6_the_original_measured_limit_height_on_any_true_receding_positive_box_is_smooth_and_maximal_at_the_same_physical_parameter_and_real_first_jet
 (G:ℝ→Cov2)(U:Set (ℝ×E))(openU:IsOpen U)
 (gS:∀i j,ContDiffOn ℝ ∞ (fun q:ℝ×E=>G q.1 q.2 i j) U)
 (gN:∀q∈U,(G q.1 q.2).det<0)(gSym:∀q∈U,(G q.1 q.2).transpose=G q.1 q.2)
 (gLor:∀q∈U,∃A:E≃L[ℝ]E,∀v w,actualFillingPair4 (G q.1 q.2) v w=graphMinkowskiPair (A v) (A w))
 (c:ℝ)(h:V→ℝ)(z:V)(event:(c,actualAxisRepack.symm (h z,z))∈U)(tneg:G c (actualAxisRepack.symm (h z,z)) 0 0<0)
 (m M:ℝ)(mp:0<m):
 ∃r>0,∀(s:ℕ→ℝ)(u:ℕ→V→ℝ)(R d:ℝ),0<R→R≤1→3*R<d→d≤r→Tendsto s atTop (𝓝 c)→
 (∀n,s n∈closedBall c r)→(∀n,ContDiffOn ℝ 1 (u n) (ball z d))→
 (∀y∈ball z d,Tendsto (fun n=>u n y) atTop (𝓝 (h y)))→
 (∀n y,y∈ball z d→u n y∈closedBall (h z) r ∧ ‖(actualGraphFullJetDisplay (u n) y).2.2‖≤M ∧ m≤actualGraphNativeFullJetPressure (G (s n)) (actualGraphFullJetDisplay (u n) y))→
 (∀n (φ:V→ℝ),ContDiff ℝ ∞ φ→tsupport φ⊆ball z d→
   (∫y,stationaryGraphWeakIntegrand (fun y i=>actualGraphVerticalFrozenJetFlux (G (s n)) i.succ (actualGraphFullJetDisplay (u n) y))
         (fun y=>actualGraphVerticalOriginalLowerSource (G (s n)) (actualGraphFullJetDisplay (u n) y)) φ y)=0)→
 let Ω:=interior (closedBall z (R/4))
 ContDiffOn ℝ ∞ h Ω ∧ (∀y∈Ω,c30rTod6SameFinitePhysicalMaximalEquation G c h y) ∧
 ∃b:ℕ→ℕ,StrictMono b ∧ ∀y∈Ω,Tendsto (fun n=>actualGraphFullJetDisplay (u (b n)) y) atTop (𝓝 (actualGraphFullJetDisplay h y)):=by
 obtain ⟨L,lg⟩:=gLor _ event
 have screen:=c30rTod6_the_actual_timelike_vertical_in_the_original_lorentz_writer_gives_its_own_inverse_conormal_screen _ (isUnit_iff_ne_zero.mpr (gN _ event).ne) L lg tneg
 obtain ⟨r,K,O,rp,kc,kv,EV,P,KO,_,yes⟩:=actualGraph_one_real_tilted_pressure_margin_pays_one_convex_compact_first_jet_chamber_for_every_nearby_parameter
   G U openU gS gN c (h z) z event (gSym _ event) screen m M mp
 refine ⟨r,rp,?_⟩; intro s u R d rad r1 hd dr cs sp uc lim bound weak
 have inK(n:ℕ):MapsTo (actualGraphFullJetDisplay (u n)) (ball z d) K:=by
   intro y hy
   obtain ⟨height,slope,pressure⟩:=bound n y hy
   let p:V:=(actualGraphFullJetDisplay (u n) y).2.2
   have pb:p∈closedBall (0:V) M:=by rw [mem_closedBall,dist_zero_right];exact slope
   exact yes (s n) (sp n) y ((ball_subset_closedBall.trans (closedBall_subset_closedBall dr)) hy) (u n y) height p pb pressure
 exact tod6_receding_sequences_on_a_single_parameter_window_recover_the_same_limit_height_and_all_its_jets G U O gS gN gSym gLor EV P c r rp K kc kv KO s sp cs u h z R d rad r1 hd uc inK lim weak

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_measured_limit_height_on_any_true_receding_positive_box_is_smooth_and_maximal_at_the_same_physical_parameter_and_real_first_jet
