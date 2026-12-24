import C30RSeatEndsPhysicalReturn
import C30RSeatEndsTrueBoost
open Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

def orientedStationaryTime (b:Bool)(t:ℝ):ℝ:=if b then t else -t
private theorem oriented_sum (b:Bool)(s t:ℝ):orientedStationaryTime b (s+t)=orientedStationaryTime b s+orientedStationaryTime b t:=by
  cases b <;> simp [orientedStationaryTime,add_comm]
private theorem scale_twice (z:M×SpaceTimeModel)(b c:ℝ):phaseScale b (phaseScale c z)=phaseScale (b*c) z:=
  Prod.ext rfl (smul_smul b c z.2)
def orbitCalibratedPhase (H:ClassificationInput (M:=M) (S:=S))(b:Bool)(κ:ℝ)(z:M×SpaceTimeModel)(t:ℝ):M×SpaceTimeModel:=
  phaseScale (Real.exp (-(κ*t))) (H.stationaryPhase (orientedStationaryTime b t) z)

/-- One genuine period and its actual measured multiplier produce an
explicit periodic orbit frame whose physical action has a CONSTANT exponent
at all intermediate times, not just at integer multiples of the period. -/
theorem the_explicit_original_axis_frame_is_periodic_and_reads_its_measured_constant_boost_at_all_real_times
    (H:ClassificationInput (M:=M) (S:=S))(b:Bool)(T κ:ℝ)(z:M×SpaceTimeModel)
    (ret:H.stationaryPhase (orientedStationaryTime b T) z=phaseScale (Real.exp (κ*T)) z) :
    let Z:=orbitCalibratedPhase H b κ z
    Z 0=z ∧ (∀t,(Z t).1=H.flow.eval (orientedStationaryTime b t) z.1) ∧
    (∀t,Z (t+T)=Z t) ∧ ∀s t,H.stationaryPhase (orientedStationaryTime b s) (Z t)=
       phaseScale (Real.exp (κ*s)) (Z (s+t)) := by
  intro Z
  obtain ⟨group,linear,id0⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
  have zerot:orientedStationaryTime b 0=0:=by cases b <;> simp [orientedStationaryTime]
  refine ⟨?_,fun _=>rfl,?_,?_⟩
  · change phaseScale (Real.exp (-(κ*0))) (H.stationaryPhase (orientedStationaryTime b 0) z)=z
    rw [zerot,id0,mul_zero,neg_zero,Real.exp_zero];exact Prod.ext rfl (one_smul ℝ z.2)
  · intro t
    change phaseScale (Real.exp (-(κ*(t+T)))) (H.stationaryPhase (orientedStationaryTime b (t+T)) z)=_
    rw [oriented_sum,←group,ret,linear,scale_twice,←Real.exp_add]
    have g:-(κ*(t+T))+κ*T= -(κ*t):=by ring
    rw [g];rfl
  · intro s t
    change H.stationaryPhase (orientedStationaryTime b s) (phaseScale _ (H.stationaryPhase (orientedStationaryTime b t) z))=
      phaseScale _ (phaseScale _ (H.stationaryPhase (orientedStationaryTime b (s+t)) z))
    rw [linear,group,oriented_sum,scale_twice,←Real.exp_add]
    have g:κ*s+ -(κ*(s+t))= -(κ*t):=by ring
    rw [g]

private theorem positive_cross_reciprocal (G:ChartBilinear)(u v:SpaceTimeModel)(a c:ℝ)
    (ap:0<a)(pos:0<G u v)(e:G (a • u) (c • v)=G u v):c=a⁻¹:=by
  have m:G (a • u) (c • v)=a*(c*G u v):=calc
    G (a • u) (c • v)=(a • G u) (c • v):=congrArg (fun f:SpaceTimeModel→L[ℝ]ℝ=>f (c • v)) (G.map_smul a u)
    _=a*(G u (c • v)):=rfl
    _=a*(c*G u v):=congrArg (fun w:ℝ=>a*w) ((G u).map_smul c v)
  have h:a*c=1:=mul_right_cancel₀ pos.ne' (show a*c*G u v=1*G u v by rw [mul_assoc,←m,e,one_mul])
  exact (eq_div_iff ap.ne').mpr (mul_comm c a ▸ h) |>.trans (one_div a)

theorem the_other_actual_normal_of_a_returning_physical_corner_has_the_reciprocal_measured_multiplier
    {H:ClassificationInput (M:=M) (S:=S)}{o:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}
    (A:H.ActualDoubleAxisMark o)(b:Bool)(t a:ℝ)(ap:0<a)(fixed:H.actualSeparatedStationaryHomeomorph t o=o)
    (hit:H.stationaryPhase t (A.phase b)=phaseScale a (A.phase b)):
    H.stationaryPhase t (A.phase (!b))=phaseScale a⁻¹ (A.phase (!b)) := by
  have other(m)(eq:H.actualSeparatedStationaryHomeomorph t o=m)(B:H.ActualDoubleAxisMark m):
      ∃c>0,H.stationaryPhase t (A.phase (!b))=phaseScale c (B.phase (!b)):=by
    subst m
    exact (ActualDoubleAxisMark.the_true_stationary_translation_carries_one_axis_of_the_selected_origin_to_the_true_positive_ray_of_any_independent_mark_at_the_actual_transported_label o t (!b) A B).1
  obtain ⟨c,cp,other⟩:=other o fixed A
  let p:=o.point
  let u:SpaceTimeModel:=(A.phase b).2;let v:SpaceTimeModel:=(A.phase (!b)).2
  let F:SpaceTimeModel→L[ℝ]SpaceTimeModel:=H.framePush t p
  let G:ChartBilinear:=H.g p;let G':ChartBilinear:=H.g (H.flow.eval t p)
  have pf:H.flow.eval t p=p:=show (H.stationaryPhase t (A.phase b)).1=(phaseScale a (A.phase b)).1 from congrArg Prod.fst hit
  let metric:M→ChartBilinear:=fun m=>H.g m
  have E:G'=G:=congrArg metric pf
  have hu:F u=a • u:=congrArg Prod.snd hit
  have hv:F v=c • v:=congrArg Prod.snd other
  have inner:G' (F u) (F v)=G u v:=H.framePush_pair t p u v
  rw [hu,hv,E] at inner
  have pos0:0<H.g p (A.phase true).2 (A.phase false).2:=by
    have h:=(A.each_arbitrarily_gauged_true_outgoing_axis_has_its_own_positive_pair_and_half_normalized_reciprocal_incoming_axis 1 zero_lt_one).1
    simpa only [ActualDoubleAxisMark.gaugedOutgoing,one_smul] using h
  have cross:0<G u v:=by
    cases b
    · exact (actualMetric_symmetry H.g H.lorentz p (A.phase true).2 (A.phase false).2) ▸ pos0
    · exact pos0
  simpa only [positive_cross_reciprocal G u v a c ap cross inner] using other
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_explicit_original_axis_frame_is_periodic_and_reads_its_measured_constant_boost_at_all_real_times
#print axioms EMClassification.C30RSeatEnds.the_other_actual_normal_of_a_returning_physical_corner_has_the_reciprocal_measured_multiplier
