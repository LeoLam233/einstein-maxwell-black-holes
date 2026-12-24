import C30RSeatEndsAffineLift
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def originalAffineGaugeRead (u v:ℝ)(b:ℝ×ℝ):ℝ×ℝ:=(b.1/u,u*b.2/v)
private theorem twice (a c:ℝ)(z:M×SpaceTimeModel):phaseScale a (phaseScale c z)=phaseScale (a*c) z:=Prod.ext rfl (smul_smul a c z.2)
private theorem one (z:M×SpaceTimeModel):phaseScale 1 z=z:=Prod.ext rfl (one_smul ℝ z.2)

theorem independently_positive_scaling_both_original_phases_transports_the_exact_physical_affine_reading
    (H:ClassificationInput (M:=M) (S:=S)){z w:M×SpaceTimeModel}{r:ℝ×ℝ}(paid:ActualAffineRead H z w r)
    {u v:ℝ}(up:0<u)(vp:0<v):ActualAffineRead H (phaseScale u z) (phaseScale v w) (originalAffineGaugeRead u v r):=by
  obtain ⟨zero,init⟩:=true_zero_read H (phaseScale u z)
  obtain ⟨inI,ph⟩:=H.restarting_the_original_maximal_geodesic_at_an_attained_positively_rescaled_physical_phase_keeps_its_exact_event_and_velocity_for_every_signed_time_of_the_restarted_geodesic (phaseScale u z) z 0 u up zero init r.1 paid.1
  rw [add_zero] at inI ph
  refine ⟨inI,div_pos (mul_pos up paid.2.1) vp,?_⟩
  change H.originalCenteredAffinePhase (phaseScale u z) (r.1/u)=phaseScale (u*r.2/v) (phaseScale v w)
  rw [ph,paid.2.2,twice,twice,div_mul_cancel₀ _ vp.ne']

private theorem undoRead (d:ℝ×ℝ){u v:ℝ}(up:u≠0)(vp:v≠0):
    originalAffineGaugeRead u v (originalAffineGaugeRead u⁻¹ v⁻¹ d)=d:=by
  apply Prod.ext
  · change d.1/u⁻¹/u=d.1;field_simp [up]
  · change u*(u⁻¹*d.2/v⁻¹)/v=d.2;field_simp [up,vp]

theorem independent_positive_gauges_preserve_uniqueness_of_the_real_affine_read_including_its_two_physical_normalizations
    (H:ClassificationInput (M:=M) (S:=S)){z w:M×SpaceTimeModel}{r:ℝ×ℝ}
    (only:∀e,ActualAffineRead H z w e→e=r){u v:ℝ}(up:0<u)(vp:0<v)(e:ℝ×ℝ)
    (re:ActualAffineRead H (phaseScale u z) (phaseScale v w) e):e=originalAffineGaugeRead u v r:=by
  have back:=independently_positive_scaling_both_original_phases_transports_the_exact_physical_affine_reading H re (inv_pos.mpr up) (inv_pos.mpr vp)
  rw [twice,twice,inv_mul_cancel₀ up.ne',inv_mul_cancel₀ vp.ne',one,one] at back
  have eq:=congrArg (originalAffineGaugeRead u v) (only _ back)
  simpa only [undoRead e up.ne' vp.ne'] using eq

/-- A new normalized intrinsic mark on an entire invariant region retains
the global affine clock, zero, and uniform strict advance. The original
physical a-priori continuous choice of scales is NOT needed: smoothness
of an observer-normalized chart is a separate, geometric conclusion. -/
theorem a_positive_physical_change_of_intrinsic_scale_preserves_every_actual_read_of_the_entire_stationary_sheet
   {Y:Type*}(H:ClassificationInput (M:=M) (S:=S))(k:Y→M×SpaceTimeModel)(P:ℝ→Y→Y)(b:ℝ→Y→ℝ×ℝ)
   (α:Y→ℝ)(hp:∀y,0<α y)(z:∀y,P 0 y=y)
   (base:∀y,b 0 y=(0,1))(paid:∀s y,let w:=H.stationaryPhase s (k (P (-s) y));ActualAffineRead H (k y) w (b s y) ∧ (∀e,ActualAffineRead H (k y) w e→e=b s y))
   (up:Bool)(A:ℝ)(advance:∀s t:ℝ,A≤(if up then t-s else s-t)→∀y,(b s y).1<(b t y).1):
   let L:=fun y=>phaseScale (α y) (k y)
   let d:=fun s y=>originalAffineGaugeRead (α y) (α (P (-s) y)) (b s y)
   (∀s y,let w:=H.stationaryPhase s (L (P (-s) y));ActualAffineRead H (L y) w (d s y) ∧ (∀e,ActualAffineRead H (L y) w e→e=d s y)) ∧
   (∀y,d 0 y=(0,1)) ∧ ∀s t:ℝ,A≤(if up then t-s else s-t)→∀y,(d s y).1<(d t y).1:=by
  intro L d
  obtain ⟨_,lin,_⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
  refine ⟨?_,?_,?_⟩
  · intro s y w
    change ActualAffineRead H (phaseScale (α y) (k y)) (H.stationaryPhase s (phaseScale _ _)) _ ∧ (∀e,ActualAffineRead H (phaseScale _ _) (H.stationaryPhase s (phaseScale _ _)) e→e=d s y)
    rw [lin]
    exact ⟨independently_positive_scaling_both_original_phases_transports_the_exact_physical_affine_reading H (paid s y).1 (hp y) (hp _),
      independent_positive_gauges_preserve_uniqueness_of_the_real_affine_read_including_its_two_physical_normalizations H (paid s y).2 (hp y) (hp _)⟩
  · intro y
    change originalAffineGaugeRead _ _ (b 0 y)=(0,1);rw [neg_zero,z,base]
    simp only [originalAffineGaugeRead,zero_div,mul_one,div_self (hp y).ne']
  · intro s t st y
    exact div_lt_div_of_pos_right (advance s t st y) (hp y)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_positive_physical_change_of_intrinsic_scale_preserves_every_actual_read_of_the_entire_stationary_sheet
