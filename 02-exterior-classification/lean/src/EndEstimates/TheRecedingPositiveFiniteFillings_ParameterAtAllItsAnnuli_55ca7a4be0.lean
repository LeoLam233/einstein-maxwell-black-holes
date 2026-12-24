import C30RTod6OneAndTheSameActualFirstJetLimitOnTheMovingFiniteComparisonRimInheritsTheTrueNonstationaryWeakEquationAndItsClassicalMaximalHeight
import TOD4_GRAPH_ACTUAL_COUNTABLE_COMPACT_EXHAUSTION_DIAGONAL_R2

namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "J" => ActualGraphFullJet
local notation "QJ" => ActualGraphParameterJet

private theorem tod6_the_true_frozen_full_jet_and_written_hessian_depend_only_on_the_actual_local_height
 (v w:V→ℝ)(x:V)(h:v=ᶠ[𝓝 x]w):
 actualGraphFullJetDisplay v x=actualGraphFullJetDisplay w x ∧ graphCoreHessian v x=graphCoreHessian w x:=by
 have D:fderiv ℝ v=ᶠ[𝓝 x]fderiv ℝ w:=h.fderiv
 have e:actualGraphFullJetDisplay v x=actualGraphFullJetDisplay w x:=by
   simp only [actualGraphFullJetDisplay,h.self_of_nhds,h.fderiv_eq (𝕜:=ℝ)]
 refine ⟨e,?_⟩
 funext i j
 have m:graphDir (endUnitAxis j) v=ᶠ[𝓝 x]graphDir (endUnitAxis j) w:=
   D.mono (fun y hy=>congrArg (fun a:V→L[ℝ]ℝ=>a (endUnitAxis j)) hy)
 exact congrArg (fun a:V→L[ℝ]ℝ=>a (endUnitAxis i)) (m.fderiv_eq (𝕜:=ℝ))

/-- Diagonalize the full actual jet, not just the height or the list of
formal word values. Re-extract on each chart along the diagonal so the
locally solved classical equation survives as a theorem of the same
global germ; closedness of a putative space of smooth solutions is not
assumed. -/
theorem tod6_a_single_punctured_positive_graph_and_parameter_inherit_the_genuine_jet_and_every_local_equation
 (Ω:ℕ→Opens V)(D:Opens V)(cover:(⋃k:ℕ,(Ω k:Set V))=D)
 (s:ℕ→ℝ)(δ:ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (L:ℝ→(V→ℝ)→V→Prop)(respect:∀t v w x,v=ᶠ[𝓝 x]w→L t w x→L t v x)
 (pick:∀k(r:ℕ→ℕ),StrictMono r→∃(b:ℕ→ℕ)(t:ℝ)(w:V→ℝ),StrictMono b ∧
   Tendsto (fun n=>s (r (b n))) atTop (𝓝 t) ∧ ContDiffOn ℝ ∞ w (Ω k) ∧
   (∀x∈Ω k,Tendsto (fun n=>actualGraphFullJetDisplay (u (r (b n))) x) atTop (𝓝 (actualGraphFullJetDisplay w x))) ∧
   ∀x∈Ω k,L t w x):
 ∃(d:ℕ→ℕ)(s₀:ℝ)(w:V→ℝ),StrictMono d ∧ s₀∈Icc δ 1 ∧ Tendsto (fun n=>s (d n)) atTop (𝓝 s₀) ∧
 ContDiffOn ℝ ∞ w D ∧ (∀x∈D,Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) x) atTop (𝓝 (actualGraphFullJetDisplay w x))) ∧ ∀x∈D,L s₀ w x:=by
 classical
 let X:=fun k:ℕ=>ℝ × ({x:V // x∈Ω k}→J)
 let v:(k:ℕ)→ℕ→X k:=fun k n=>(s n,fun x=>actualGraphFullJetDisplay (u n) x.1)
 have compact(k:ℕ)(r:ℕ→ℕ)(inc:StrictMono r):∃(b:ℕ→ℕ)(a:X k),StrictMono b ∧ Tendsto (fun n=>v k (r (b n))) atTop (𝓝 a):=by
   obtain ⟨b,t,w,hb,st,_,jc,_⟩:=pick k r inc
   refine ⟨b,(t,fun x=>actualGraphFullJetDisplay w x.1),hb,?_⟩
   exact st.prodMk_nhds (tendsto_pi_nhds.mpr (fun x=>jc x.1 x.2))
 obtain ⟨d,A,hd,conv⟩:=actualGraph_one_diagonal_for_all_exhaustion_readouts X v compact
 let s₀:ℝ:=(A 0).1
 have sConv:Tendsto (fun n=>s (d n)) atTop (𝓝 s₀):=continuous_fst.continuousAt.tendsto.comp (conv 0)
 have data(k:ℕ)(x:V)(hx:x∈Ω k):Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) x) atTop (𝓝 ((A k).2 ⟨x,hx⟩)):=
   (tendsto_pi_nhds.mp (continuous_snd.continuousAt.tendsto.comp (conv k))) ⟨x,hx⟩
 have one(k:ℕ):∃w:V→ℝ,ContDiffOn ℝ ∞ w (Ω k) ∧
   (∀x∈Ω k,Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) x) atTop (𝓝 (actualGraphFullJetDisplay w x))) ∧ ∀x∈Ω k,L s₀ w x:=by
   obtain ⟨b,t,w,hb,sc,reg,jc,law⟩:=pick k d hd
   have et:s₀=t:=tendsto_nhds_unique (sConv.comp hb.tendsto_atTop) sc
   refine ⟨w,reg,?_,et.symm ▸ law⟩
   intro x hx
   have e:(A k).2 ⟨x,hx⟩=actualGraphFullJetDisplay w x:=tendsto_nhds_unique ((data k x hx).comp hb.tendsto_atTop) (jc x hx)
   rw [←e];exact data k x hx
 choose W reg Jc law using one
 have val(k:ℕ)(x:V)(hx:x∈Ω k):Tendsto (fun n=>u (d n) x) atTop (𝓝 (W k x)):=
   (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp (Jc k x hx)
 have contains {x:V}(hx:x∈D):∃k,x∈Ω k:=Set.mem_iUnion.mp (cover.symm ▸ hx)
 let w:V→ℝ:=fun x=>if hx:x∈D then W (Classical.choose (contains hx)) x else 0
 have germ(k:ℕ)(x:V)(hx:x∈Ω k):w=ᶠ[𝓝 x]W k:=by
   filter_upwards [(Ω k).isOpen.eventually_mem hx] with y hy
   have yD:y∈D:=by
     change y∈(D:Set V);rw [←cover];exact Set.mem_iUnion.mpr ⟨k,hy⟩
   simp only [w,dif_pos yD]
   exact tendsto_nhds_unique (val _ y (Classical.choose_spec (contains yD))) (val k y hy)
 refine ⟨d,s₀,w,hd,isClosed_Icc.mem_of_tendsto sConv (.of_forall (fun n=>sp (d n))),sConv,?_,?_,?_⟩
 · intro x hx
   obtain ⟨k,hk⟩:=contains hx
   exact (((reg k).contDiffAt ((Ω k).isOpen.mem_nhds hk)).congr_of_eventuallyEq (germ k x hk)).contDiffWithinAt
 · intro x hx
   obtain ⟨k,hk⟩:=contains hx
   rw [(tod6_the_true_frozen_full_jet_and_written_hessian_depend_only_on_the_actual_local_height w (W k) x (germ k x hk)).1]
   exact Jc k x hk
 · intro x hx
   obtain ⟨k,hk⟩:=contains hx
   exact respect s₀ w (W k) x (germ k x hk) (law k x hk)


/-- The larger box and its eventual unmodified filling index belong to
this one compact annulus. Different boxes may enter the true domain at
different indices. The metric family and the original graphs are fixed. -/
structure C30RTod6OneOriginalBufferedPositiveBoxForRecedingFiniteFillings (G:ℝ→Cov2)(s:ℕ→ℝ)(u:ℕ→V→ℝ) where
 U:Set (ℝ×E)
 O:Opens QJ
 gS:∀i j,ContDiffOn ℝ ∞ (fun z:ℝ×E=>G z.1 z.2 i j) U
 gN:∀z∈U,(G z.1 z.2).det<0
 gSym:∀z∈U,(G z.1 z.2).transpose=G z.1 z.2
 gLor:∀z∈U,∃A:E≃L[ℝ]E,∀v w,actualFillingPair4 (G z.1 z.2) v w=graphMinkowskiPair (A v) (A w)
 EV:MapsTo actualGraphNativeFullJetParameterEvent O U
 pressure:∀p∈O,0<actualGraphNativeFullJetPressure (G p.1) p.2
 K:Set J
 kc:IsCompact K
 kv:Convex ℝ K
 KO:Icc (0:ℝ) 1 ×ˢ K⊆O
 z:V
 R:ℝ
 d:ℝ
 rp:0<R
 r1:R≤1
 room:3*R<d
 first:ℕ
 uc:∀n≥first,ContDiffOn ℝ 1 (u n) (ball z d)
 inK:∀n≥first,MapsTo (actualGraphFullJetDisplay (u n)) (ball z d) K
 weak:∀n≥first,∀φ:V→ℝ,ContDiff ℝ ∞ φ→tsupport φ⊆ball z d→
   (∫y,stationaryGraphWeakIntegrand
    (fun y i=>actualGraphVerticalFrozenJetFlux (G (s n)) i.succ (actualGraphFullJetDisplay (u n) y))
    (fun y=>actualGraphVerticalOriginalLowerSource (G (s n)) (actualGraphFullJetDisplay (u n) y)) φ y)=0

def C30RTod6OneOriginalBufferedPositiveBoxForRecedingFiniteFillings.core {G:ℝ→Cov2}{s:ℕ→ℝ}{u:ℕ→V→ℝ}
 (A:C30RTod6OneOriginalBufferedPositiveBoxForRecedingFiniteFillings G s u):Opens V:=
 ⟨interior (closedBall A.z (A.R/4)),isOpen_interior⟩

def c30rTod6SameFinitePhysicalMaximalEquation (G:ℝ→Cov2)(t:ℝ)(w:V→ℝ)(y:V):Prop:=
 actualGraphTiltedWrittenJetResidual (fun i=>actualGraphVerticalFrozenJetFlux (G t) i.succ)
 (actualGraphVerticalOriginalLowerSource (G t)) (actualGraphFullJetDisplay w y) (graphCoreHessian w y)=0

private theorem tod6_every_receding_subsequence_still_pays_the_true_flow_and_full_height_source_on_its_unchanged_finite_annulus
 (G:ℝ→Cov2)(δ:ℝ)(dn:0≤δ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (A:C30RTod6OneOriginalBufferedPositiveBoxForRecedingFiniteFillings G s u)(r:ℕ→ℕ)(hr:StrictMono r):
 ∃(b:ℕ→ℕ)(t:ℝ)(w:V→ℝ),StrictMono b ∧ Tendsto (fun n=>s (r (b n))) atTop (𝓝 t) ∧ ContDiffOn ℝ ∞ w A.core ∧
   (∀x∈A.core,Tendsto (fun n=>actualGraphFullJetDisplay (u (r (b n))) x) atTop (𝓝 (actualGraphFullJetDisplay w x))) ∧
   ∀x∈A.core,c30rTod6SameFinitePhysicalMaximalEquation G t w x:=by
 let tail:ℕ→ℕ:=fun n=>A.first+n
 have tr:StrictMono tail:=fun i j h=>Nat.add_lt_add_left h A.first
 let q:=r∘tail
 have qm(n:ℕ):A.first≤q n:=
   (Nat.le_add_right A.first n).trans (hr.id_le (tail n))
 have center(n:ℕ):A.z∈closedBall A.z (A.R/8):=mem_closedBall_self (by linarith only [A.rp])
 obtain ⟨b,t,_,w,hb,_,_,sm,tc,_,_,_,jc,_,law⟩:=
   c30rTod6_filling_graphs_on_the_true_positive_comparison_rim_give_one_smooth_maximal_limit_with_the_original_height_source_the_same_moving_event_and_its_three_convergent_slopes
    G A.U A.O A.gS A.gN A.gSym A.gLor A.EV A.pressure A.K A.kc A.kv A.KO δ dn (s∘q) (fun n=>sp (q n)) (u∘q)
    A.z A.R A.d A.rp A.r1 A.room (fun _=>A.z) center (fun n=>A.uc (q n) (qm n)) (fun n=>A.inK (q n) (qm n))
    (fun n φ c m=>A.weak (q n) (qm n) φ c m)
 exact ⟨tail∘b,t,w,tr.comp hb,tc,sm,jc,law⟩

/-- A cover of the positive punctured co-rotating room by buffered physical
boxes gives one actual smooth maximal graph, at one limiting parameter, of
all the receding fillings. No C1 or smooth solution on the punctured room,
no compatibility of local chosen solutions, and no separate constant
parameter on any of the annuli are inputs. The full moving family retains
its original nonstationary height source. -/
theorem c30rTod6_every_receding_finite_filling_family_on_a_true_punctured_positive_collar_has_one_smooth_graph_one_parameter_and_the_physical_full_first_jet_on_all_its_annuli
 (G:ℝ→Cov2)(δ:ℝ)(dn:0≤δ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (A:ℕ→C30RTod6OneOriginalBufferedPositiveBoxForRecedingFiniteFillings G s u)
 (D:Opens V)(cover:(⋃k:ℕ,((A k).core:Set V))=D):
 ∃(d:ℕ→ℕ)(s₀:ℝ)(w:V→ℝ),StrictMono d ∧ s₀∈Icc δ 1 ∧ Tendsto (fun n=>s (d n)) atTop (𝓝 s₀) ∧
 ContDiffOn ℝ ∞ w D ∧ (∀y∈D,Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) y) atTop (𝓝 (actualGraphFullJetDisplay w y))) ∧
 ∀y∈D,c30rTod6SameFinitePhysicalMaximalEquation G s₀ w y:=by
 apply tod6_a_single_punctured_positive_graph_and_parameter_inherit_the_genuine_jet_and_every_local_equation
    (fun k=>(A k).core) D cover s δ sp u (c30rTod6SameFinitePhysicalMaximalEquation G)
 · intro t v w y he hw
   obtain ⟨jet,hess⟩:=tod6_the_true_frozen_full_jet_and_written_hessian_depend_only_on_the_actual_local_height v w y he
   simpa only [c30rTod6SameFinitePhysicalMaximalEquation,jet,hess] using hw
 · intro k r hr
   exact tod6_every_receding_subsequence_still_pays_the_true_flow_and_full_height_source_on_its_unchanged_finite_annulus G δ dn s sp u (A k) r hr

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_receding_finite_filling_family_on_a_true_punctured_positive_collar_has_one_smooth_graph_one_parameter_and_the_physical_full_first_jet_on_all_its_annuli
