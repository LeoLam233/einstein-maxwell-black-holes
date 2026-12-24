import TOD4_TOD5_GRAPH_ACTUAL_ONE_REGULAR_TILTED_EVENT_PAYS_A_FIXED_CONVEX_COMPACT_PRESSURE_CHAMBER_FOR_ALL_NEARBY_ORIGINAL_METRICS_AND_GRAPH_CHORDS_R3
import TOD4_TOD5_GRAPH_ACTUAL_THE_ONE_COMPACT_PHYSICAL_TILTED_JET_FAMILY_PRODUCES_ITS_OWN_UNIFORM_ELLIPTIC_SYMBOL_ON_A_FULL_BUFFER_R5

namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace MeasureTheory Matrix
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The compact actual native jet room for the one measured graph.
This is chosen solely from geometric bounds on that graph and is
available before any weak test, integrability, or regularity upgrade. -/
structure C30RTod5PhysicalWeakJetChamber
    (G:Cov2)(u:SpaceModel→ℝ)(z:SpaceModel)(d:ℝ) where
  K : Set ActualGraphFullJet
  V : Opens ActualGraphFullJet
  e : ℝ
  ep : 0<e
  compact : IsCompact K
  convex : Convex ℝ K
  sub : K⊆V
  actual : ∀x∈closedBall z (d/2),actualGraphFullJetDisplay u x∈K
  smoothFlux : ∀i:Ix4,ContDiffOn ℝ ∞ (actualGraphVerticalFrozenJetFlux G i) V
  smoothSource : ContDiffOn ℝ ∞ (actualGraphVerticalOriginalLowerSource G) V
  elliptic : ∀a∈V,∀v:SpaceModel,e*‖v‖^2≤∑i:Ix3,
    (∑j:Ix3,fderiv ℝ (actualGraphVerticalFrozenJetFlux G i.succ) a (0,0,endUnitAxis j)*v j)*v i
  symbolSym : ∀a∈V,∀i j:Ix3,
    fderiv ℝ (actualGraphVerticalFrozenJetFlux G i.succ) a (0,0,endUnitAxis j)=
      fderiv ℝ (actualGraphVerticalFrozenJetFlux G j.succ) a (0,0,endUnitAxis i)

private theorem c30rTod5_smooth_fixed_zero_parameter_section_of_one_written_family
    (F:ActualGraphParameterJet→ℝ)(O:Set ActualGraphParameterJet)(V:Set ActualGraphFullJet)
    (maps:MapsTo (fun a:ActualGraphFullJet=>((0:ℝ),a)) V O)
    (fs:ContDiffOn ℝ ∞ F O):
    ContDiffOn ℝ ∞ (F ∘ (fun a:ActualGraphFullJet=>((0:ℝ),a))) V:=by
  let p:ActualGraphFullJet→ActualGraphParameterJet:=fun a=>((0:ℝ),a)
  have ps:ContDiff ℝ ∞ p:=contDiff_const.prodMk contDiff_id
  exact fs.comp ps.contDiffOn maps

/-- Fix the actual signed proper graph before choosing its physical
strictly elliptic compact chamber. The measured pressure floor and
the true jet budget are sufficient; the genuine stationary or tilted
weak equation is a later consumer. -/
theorem c30rTod5_one_measured_regular_graph_jet_and_its_positive_pressure_pay_one_actual_fixed_compact_elliptic_chamber
    (G:Cov2)(W:Set SpaceTimeModel)(Wo:IsOpen W)
    (gC:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) W)
    (gd:∀z∈W,(G z).det<0)(gs:∀z∈W,(G z).transpose=G z)
    (lor:∀z∈W,∃ J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀a b,actualFillingPair4 (G z) a b=graphMinkowskiPair (J a) (J b))
    (u:SpaceModel→ℝ)(z:SpaceModel)(zc:actualAxisRepack.symm (0,z)∈W)
    (screen:∀v:SpaceTimeModel,v 0=0→
      0≤chartB (fun _=>(G (actualAxisRepack.symm (0,z)))⁻¹) 0 v v)
    (uz:u z=0)(d μ M:ℝ)(dp:0<d)(μp:0<μ)(L:NNReal)
    (lip:LipschitzOnWith L u (closedBall z d))
    (bound:∀x∈closedBall z (d/2),‖(actualGraphFullJetDisplay u x).2.2‖≤M ∧
      μ≤actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay u x)):
    ∃r>0,r≤d ∧ Nonempty (C30RTod5PhysicalWeakJetChamber G u z r):=by
  let B:ℝ→Cov2:=fun _=>G
  let U:Set (ℝ×SpaceTimeModel):=univ×ˢW
  have Uo:IsOpen U:=isOpen_univ.prod Wo
  have sC(i j:Ix4):ContDiffOn ℝ ∞ (fun x:ℝ×SpaceTimeModel=>B x.1 x.2 i j) U:=
    (gC i j).comp contDiff_snd.contDiffOn (fun _ h=>h.2)
  have sd(x:ℝ×SpaceTimeModel)(hx:x∈U):(B x.1 x.2).det<0:=gd _ hx.2
  have sy(x:ℝ×SpaceTimeModel)(hx:x∈U):(B x.1 x.2).transpose=B x.1 x.2:=gs _ hx.2
  have sl(x:ℝ×SpaceTimeModel)(hx:x∈U):∃ J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
    ∀a b,actualFillingPair4 (B x.1 x.2) a b=graphMinkowskiPair (J a) (J b):=lor _ hx.2
  obtain ⟨r,K,O,rp,Kc,Kv,ev,pp,KO,_,yes⟩:=
    actualGraph_one_real_tilted_pressure_margin_pays_one_convex_compact_first_jet_chamber_for_every_nearby_parameter
      B U Uo sC sd 0 0 z ⟨mem_univ _,zc⟩ (gs _ zc) screen μ M μp
  let A:Set ℝ:=closedBall 0 r
  have a0:(0:ℝ)∈A:=mem_closedBall_self rp.le
  have event:MapsTo actualGraphNativeFullJetParameterEvent O U:=ev
  have press:∀a∈O,0<actualGraphNativeFullJetPressure (B a.1) a.2:=pp
  obtain ⟨V,e,ep,KV,VO,_,form⟩:=
    actualGraph_the_true_lorentz_parameter_chamber_pays_one_buffered_uniform_ellipticity_for_its_own_tilted_graphs
      B U O sC sd sy sl event press A (isCompact_closedBall _ _) K Kc KO 0 a0
  obtain ⟨FC,SC,_,_⟩:=
    actualGraph_one_joint_original_metric_family_pays_all_true_tilted_flux_partials_and_its_same_height_source
      B U O sC sd event press
  let I:ActualGraphFullJet→ActualGraphParameterJet:=fun a=>(0,a)
  have Iv:MapsTo I V O:=fun a ha=>VO a ha
  let parameterFlux (i:Ix4) (p:ActualGraphParameterJet):ℝ:=actualGraphVerticalFrozenJetFlux (B p.1) i p.2
  let parameterSource (p:ActualGraphParameterJet):ℝ:=actualGraphVerticalOriginalLowerSource (B p.1) p.2
  have fpin(i:Ix4):ContDiffOn ℝ ∞ (parameterFlux i) (O:Set ActualGraphParameterJet):=FC i
  have spin:ContDiffOn ℝ ∞ parameterSource (O:Set ActualGraphParameterJet):=SC
  have fC(i:Ix4):ContDiffOn ℝ ∞ (actualGraphVerticalFrozenJetFlux G i) V:=by
    have pin:ContDiffOn ℝ ∞ ((parameterFlux i)∘I) (V:Set ActualGraphFullJet):=
      c30rTod5_smooth_fixed_zero_parameter_section_of_one_written_family (parameterFlux i) O V Iv (fpin i)
    have eql:((parameterFlux i)∘I)=actualGraphVerticalFrozenJetFlux G i:=rfl
    exact eql ▸ pin
  have sC':ContDiffOn ℝ ∞ (actualGraphVerticalOriginalLowerSource G) V:=by
    have pin:ContDiffOn ℝ ∞ (parameterSource∘I) (V:Set ActualGraphFullJet):=
      c30rTod5_smooth_fixed_zero_parameter_section_of_one_written_family parameterSource O V Iv spin
    have eql:(parameterSource∘I)=actualGraphVerticalOriginalLowerSource G:=rfl
    exact eql ▸ pin
  let d':=min d (r/((L:ℝ)+1))
  have Lp:0<(L:ℝ)+1:=by positivity
  have d'p:0<d':=lt_min dp (div_pos rp Lp)
  have dd:d'≤d:=min_le_left _ _
  have dr:d'*((L:ℝ)+1)≤r:=(le_div_iff₀ Lp).mp (min_le_right _ _)
  have dl:d'≤r:=by nlinarith only [dr,mul_nonneg d'p.le (NNReal.coe_nonneg L)]
  have inside:closedBall z (d'/2)⊆closedBall z (d/2):=
    closedBall_subset_closedBall (by linarith only [dd])
  have jK(x:SpaceModel)(hx:x∈closedBall z (d'/2)):actualGraphFullJetDisplay u x∈K:=by
    have xb:dist x z≤d'/2:=mem_closedBall.mp hx
    have xd:x∈closedBall z d:=mem_closedBall.mpr (by linarith only [xb,dd,dp])
    have zb:z∈closedBall z d:=mem_closedBall_self dp.le
    have hu:dist (u x) 0≤(L:ℝ)*dist x z:=by rw [←uz];exact lip.dist_le_mul x xd z zb
    have nr:norm ((actualGraphFullJetDisplay u x).2.2)≤M:=(bound x (inside hx)).1
    have ok:μ≤actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay u x):=(bound x (inside hx)).2
    have yr:x∈closedBall z r:=mem_closedBall.mpr (by linarith only [xb,dl,d'p])
    have tr:u x∈closedBall 0 r:=mem_closedBall.mpr
      (hu.trans ((mul_le_mul_of_nonneg_left (show dist x z≤d' by linarith only [xb,d'p]) (NNReal.coe_nonneg L)).trans
        (by nlinarith only [dr,d'p])))
    have pr:(actualGraphFullJetDisplay u x).2.2∈closedBall (0:SpaceModel) M:=by
      simpa only [mem_closedBall,dist_zero_right] using nr
    exact yes 0 a0 x yr (u x) tr (actualGraphFullJetDisplay u x).2.2 pr ok
  let room:C30RTod5PhysicalWeakJetChamber G u z d':={
    K:=K
    V:=V
    e:=e
    ep:=ep
    compact:=Kc
    convex:=Kv
    sub:=KV
    actual:=jK
    smoothFlux:=fC
    smoothSource:=sC'
    elliptic:=fun a ha v=>(form a ha).2 v
    symbolSym:=fun a ha i j=>(form a ha).1 i j }
  exact ⟨d',d'p,dd,⟨room⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_measured_regular_graph_jet_and_its_positive_pressure_pay_one_actual_fixed_compact_elliptic_chamber
