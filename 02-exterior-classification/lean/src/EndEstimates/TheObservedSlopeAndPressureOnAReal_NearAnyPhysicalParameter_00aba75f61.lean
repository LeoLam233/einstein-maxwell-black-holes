import C30RTod6OnTheTruePositiveAnnularRoomTheSameCompactJetAndLocalWeakEquationSufficeForFirstHolderBoundsOfTheOriginalGraphItselfWithoutAGlobalExtensionAssumption
import TOD4_TOD5_GRAPH_ACTUAL_ONE_REGULAR_TILTED_EVENT_PAYS_A_FIXED_CONVEX_COMPACT_PRESSURE_CHAMBER_FOR_ALL_NEARBY_ORIGINAL_METRICS_AND_GRAPH_CHORDS_R3

namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "J" => ActualGraphFullJet
local notation "QJ" => ActualGraphParameterJet

/-- This linear relabelling of a parameter interval preserves the actual
physical family exactly. It only lets a neighborhood of the parameter
limit enter the already checked unit-interval estimate. -/
def c30rTod6PhysicalParameterOnItsOwnClosedBall (c r t:ℝ):ℝ:=c-r+2*r*t
def c30rTod6UnitReadingOfTheSamePhysicalParameter (c r q:ℝ):ℝ:=(q-(c-r))/(2*r)

private theorem tod6_same_physical_parameter_unit_writes_both_ends_and_is_inverted_on_its_own_closed_ball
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

private theorem tod6_any_closed_physical_parameter_window_of_one_actual_weak_graph_family_pays_four_uniform_holder_slots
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
 obtain ⟨into,outof,exact₀⟩:=tod6_same_physical_parameter_unit_writes_both_ends_and_is_inverted_on_its_own_closed_ball c r rp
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

/-- A positive price for the actual conormals and a bound on their same
three spatial slopes suffice: the compact convex set and its common
physical pressure on all nearby metrics are conclusions of the central
Lorentz calculation. In particular no convex jet set valid for the entire
interval [0,1] is required on any one compact annulus. -/
theorem c30rTod6_one_original_tilted_comparison_box_uses_its_measured_pressure_and_slope_to_pay_its_four_uniform_holder_slots_on_a_genuine_nearby_physical_parameter_window
 (G:ℝ→Cov2)(U:Set (ℝ×E))(openU:IsOpen U)
 (gS:∀i j,ContDiffOn ℝ ∞ (fun q:ℝ×E=>G q.1 q.2 i j) U)
 (gN:∀q∈U,(G q.1 q.2).det<0)(gSym:∀q∈U,(G q.1 q.2).transpose=G q.1 q.2)
 (gLor:∀q∈U,∃A:E≃L[ℝ]E,∀v w,actualFillingPair4 (G q.1 q.2) v w=graphMinkowskiPair (A v) (A w))
 (c t:ℝ)(z:V)(event:(c,actualAxisRepack.symm (t,z))∈U)
 (screen:∀v:E,v 0=0→0≤chartB (fun _=>(G c (actualAxisRepack.symm (t,z)))⁻¹) 0 v v)
 (m M:ℝ)(mp:0<m):
 ∃r>0,∀(s:ℕ→ℝ)(u:ℕ→V→ℝ)(R d:ℝ),0<R→R≤1→3*R<d→d≤r→
 (∀n,s n∈closedBall c r)→(∀n,ContDiffOn ℝ 1 (u n) (ball z d))→
 (∀n y,y∈ball z d→u n y∈closedBall t r ∧ ‖(actualGraphFullJetDisplay (u n) y).2.2‖≤M ∧ m≤actualGraphNativeFullJetPressure (G (s n)) (actualGraphFullJetDisplay (u n) y))→
 (∀n (φ:V→ℝ),ContDiff ℝ ∞ φ→tsupport φ⊆ball z d→
   (∫y,stationaryGraphWeakIntegrand (fun y i=>actualGraphVerticalFrozenJetFlux (G (s n)) i.succ (actualGraphFullJetDisplay (u n) y))
         (fun y=>actualGraphVerticalOriginalLowerSource (G (s n)) (actualGraphFullJetDisplay (u n) y)) φ y)=0)→
 ∃α C:ℝ,0<α ∧ α<1 ∧ 0≤C ∧ ∀n,ActualGraphLocalScalarHolderBound (ball z (R/2)) α C (u n) ∧
   ∀i:Ix3,ActualGraphLocalScalarHolderBound (ball z (R/2)) α C (chartDirectional (endUnitAxis i) (u n)):=by
 obtain ⟨r,K,O,rp,kc,kv,EV,P,KO,_,yes⟩:=actualGraph_one_real_tilted_pressure_margin_pays_one_convex_compact_first_jet_chamber_for_every_nearby_parameter
   G U openU gS gN c t z event (gSym _ event) screen m M mp
 refine ⟨r,rp,?_⟩
 intro s u R d rad r1 hd dr sp uc bound weak
 have inK(n:ℕ):MapsTo (actualGraphFullJetDisplay (u n)) (ball z d) K:=by
   intro y hy
   obtain ⟨height,slope,pressure⟩:=bound n y hy
   let p:V:=(actualGraphFullJetDisplay (u n) y).2.2
   have pb:p∈closedBall (0:V) M:=by
     rw [mem_closedBall,dist_zero_right];exact slope
   exact yes (s n) (sp n) y ((ball_subset_closedBall.trans (closedBall_subset_closedBall dr)) hy) (u n y) height p pb pressure
 exact tod6_any_closed_physical_parameter_window_of_one_actual_weak_graph_family_pays_four_uniform_holder_slots G U O gS gN gSym gLor EV P c r rp K kc kv KO s sp u z R d rad r1 hd uc inK weak

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_original_tilted_comparison_box_uses_its_measured_pressure_and_slope_to_pay_its_four_uniform_holder_slots_on_a_genuine_nearby_physical_parameter_window
