import C30RSeatEndsActualRegularSheetClock
import C30RSeatEndsGraphFilling
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The original physical null velocity normalized to differentiate the
constructed clock to 1 is preserved by every original stationary isometry.
The two compensating factors come from the SAME actual affine reading:
one from the true derivative of the clock, one from transport of the true
spacetime phase. -/
theorem a_regular_translating_sheet_clock_picks_one_genuine_normalized_null_velocity_preserved_by_all_true_stationary_times
    {C:Type*}[TopologicalSpace C](H:ClassificationInput (M:=M) (S:=S))
    (P:ℝ→C→C)(pz:∀y,P 0 y=y)(pg:∀s t y,P (s+t) y=P s (P t y))
    (L:C→M×SpaceTimeModel)(d:ℝ→C→ℝ×ℝ)
    (read:∀s y,let w:=H.stationaryPhase s (L (P (-s) y));ActualAffineRead H (L y) w (d s y) ∧
      ∀e,ActualAffineRead H (L y) w e→e=d s y)
    (U:ℝ×C→ℝ)(e:ℝ→ℝ):
    let Ω:=SweptAffineSet d;let G:=sweptAffineMovement P d
    let phase:=fun w:ℝ×C=>H.originalCenteredAffinePhase (L w.2) w.1
    let D:=fun w:ℝ×C=>deriv (fun t=>U (t,w.2)) w.1
    let N:=fun w:ℝ×C=>phaseScale (D w)⁻¹ (phase w)
    IsOpen Ω→(∀s w,w∈Ω→U (G s w)=U w+e s)→(∀w∈Ω,∃v>0,HasDerivAt (fun x=>U (x,w.2)) v w.1)→
    (∀w∈Ω,0<D w ∧ w.1∈H.originalCenteredAffineDomain (L w.2)) ∧
    ∀s w,w∈Ω→G s w∈Ω ∧ D (G s w)=D w*(d s (P s w.2)).2 ∧ H.stationaryPhase s (N w)=N (G s w):=by
  intro Ω G phase D N oo clock ray
  have coc:=genuine_stationary_read_cocycle H L P d pz pg read
  have delivered(w:ℝ×C)(hw:w∈Ω):0<D w ∧ HasDerivAt (fun x=>U (x,w.2)) (D w) w.1 ∧
      w.1∈H.originalCenteredAffineDomain (L w.2):=by
    obtain ⟨v,vp,hd⟩:=ray _ hw
    have same:D w=v:=hd.deriv
    obtain ⟨t,hit⟩:=hw
    exact ⟨same ▸ vp,same ▸ hd,hit ▸ (read t w.2).1.1⟩
  refine ⟨fun w hw=>⟨(delivered w hw).1,(delivered w hw).2.2⟩,?_⟩
  intro s w hw
  let B:=d s (P s w.2)
  have bp:0<B.2:=(read s (P s w.2)).1.2.1
  have hit:G s w∈Ω:=by
    obtain ⟨t,r⟩:=hw
    exact ⟨s+t,(congrArg Prod.fst (coc s t w.2)).trans (congrArg (readLift _) r)⟩
  have l:HasDerivAt (readLift B) B.2⁻¹ w.1:=by
    change HasDerivAt (fun t:ℝ=>t / B.2 + B.1) B.2⁻¹ w.1
    simpa only [one_div] using (((hasDerivAt_id' w.1).div_const B.2).add_const B.1)
  have targetJet:HasDerivAt (fun t:ℝ=>U (t,P s w.2)) (D (G s w)) (readLift B w.1):=(delivered (G s w) hit).2.1
  have comp:HasDerivAt (fun t=>U (readLift B t,P s w.2)) (D (G s w)*B.2⁻¹) w.1:=
    targetJet.comp w.1 l
  have near:(fun t=>U (readLift B t,P s w.2))=ᶠ[𝓝 w.1](fun t=>U (t,w.2)+e s):=by
    filter_upwards [((continuous_id.prodMk (continuous_const (y:=w.2))).continuousAt (x:=w.1)).tendsto.eventually (oo.mem_nhds hw)] with t ht
    exact clock s (t,w.2) ht
  have scale:D (G s w)*B.2⁻¹=D w:=comp.deriv.symm.trans (near.deriv_eq.trans ((delivered w hw).2.1.add_const (e s)).deriv)
  have prod:D (G s w)=D w*B.2:=(div_eq_iff bp.ne').mp (by simpa only [div_eq_mul_inv] using scale)
  refine ⟨hit,prod,?_⟩
  have invP:P (-s) (P s w.2)=w.2:=by rw [←pg,neg_add_cancel,pz]
  have actual:ActualAffineRead H (L (P s w.2)) (H.stationaryPhase s (L w.2)) B:=by
    have v:=(read s (P s w.2)).1;rwa [invP] at v
  have ph:phase (G s w)=phaseScale B.2 (H.stationaryPhase s (phase w)):=
    (genuine_affine_translation_of_the_original_maximal_parameter_domain H (L w.2) (L (P s w.2)) s B actual).2.2 w.1 (delivered w hw).2.2
  have scalar:(D (G s w))⁻¹*B.2=(D w)⁻¹:=by rw [prod];field_simp [bp.ne',(delivered w hw).1.ne']
  obtain ⟨_,lin,_⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
  change H.stationaryPhase s (phaseScale _ (phase w))=phaseScale _ (phase (G s w))
  rw [lin,ph]
  unfold phaseScale
  simp only [smul_smul,scalar]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_regular_translating_sheet_clock_picks_one_genuine_normalized_null_velocity_preserved_by_all_true_stationary_times
