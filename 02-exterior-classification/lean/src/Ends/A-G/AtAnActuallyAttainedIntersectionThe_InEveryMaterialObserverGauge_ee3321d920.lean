import C30RSeatEndsOnEveryOrdinaryMaterialOverlapTheTrueReturnOnTheCutHasExactlyTheSameDilationAsItsActualBifurcationOriginAndRecoversThatPhysicalOriginAtItsAffineFixedCoordinate
import C30RSeatEndsGaugeRead
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- On U intersected with an ordinary completion arm the old cut point
need not be the corner. For ANY true observer normalization of its old
marked ray and the very same returned affine read B, we recover the
literal physical foot, AND the same material affine phase at every
attained A including A=0, not an assumed common-point germ. -/
theorem the_ordinary_R20_matched_origin_and_every_true_positive_observer_normalization_put_the_whole_completed_axis_on_the_same_original_affine_ray_up_to_one_constant_positive_scale
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (y:edgeOf R.sectionSet)(ord:y.val.point∉H.HplusClosed∩H.HminusClosed)
    (o:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (actual:H.OriginalSignedCutRayOrigin (k y).1 (k y).2 o)(P:ℝ)(pp:0<P)
    (fix:H.actualSeparatedStationaryHomeomorph (orientedStationaryTime (k y).1 P) o=o)
    (u w:ℝ)(up:0<u)(B:ℝ×ℝ)
    (given:ActualAffineRead H (phaseScale u (k y).2)
      (H.stationaryPhase (orientedStationaryTime (k y).1 P) (phaseScale u (k y).2)) B):
    let l:=phaseScale u (k y).2
    ∃(oMark:H.ActualDoubleAxisMark o)(r d a:ℝ),0<r ∧ 0<d ∧ 1<a ∧
      ActualAffineRead H (oMark.phase (k y).1) l (r,d) ∧
      B=((a-1)*r*d,a⁻¹) ∧
      H.stationaryPhase (orientedStationaryTime (k y).1 P) (oMark.phase (k y).1)=phaseScale a (oMark.phase (k y).1) ∧
      let A₀:=B.1/(a-1);let c:=Real.exp (-w)/d
      A₀=r*d ∧ 0<c ∧ (-A₀)∈H.originalCenteredAffineDomain l ∧
      (H.originalCenteredAffinePhase l (-A₀)).1=o.point ∧
      (∀A:ℝ,Real.exp (-w)*A-A₀∈H.originalCenteredAffineDomain l →
        c*A∈H.originalCenteredAffineDomain (oMark.phase (k y).1) ∧
        H.originalCenteredAffinePhase l (Real.exp (-w)*A-A₀)=phaseScale d⁻¹ (H.originalCenteredAffinePhase (oMark.phase (k y).1) (c*A))) ∧
      (∀A:ℝ,c*A∈H.originalCenteredAffineDomain (oMark.phase (k y).1)→
        Real.exp (-w)*A-A₀∈H.originalCenteredAffineDomain l):=by
  intro l
  let t:=orientedStationaryTime (k y).1 P
  obtain ⟨oMark,r,D,rp,inc,ret⟩:=every_ordinary_R20_material_incidence_compares_its_unique_affine_return_to_its_true_geometrical_bifurcation_boost_and_recovers_its_actual_origin R mk y ord o actual
  obtain ⟨a,gain,_,axis,unique,_,_,_⟩:=ret P pp fix
  let z:=oMark.phase (k y).1
  let d:=D/u
  have dp:0<d:=div_pos inc.2.1 up
  have one(v:M×SpaceTimeModel):phaseScale (1:ℝ) v=v:=Prod.ext rfl (one_smul ℝ _)
  have twice(v:M×SpaceTimeModel)(x y:ℝ):phaseScale x (phaseScale y v)=phaseScale (x*y) v:=Prod.ext rfl (smul_smul x y _)
  have orig:ActualAffineRead H z l (r,d):=by
    have t:=independently_positive_scaling_both_original_phases_transports_the_exact_physical_affine_reading H inc one_pos up
    simpa only [one,originalAffineGaugeRead,div_one,one_mul,l,d] using t
  obtain ⟨_,lin,_⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
  have cu:ActualAffineRead H (phaseScale u (k y).2) (phaseScale u (H.stationaryPhase t (k y).2)) B:=by simpa only [t,lin] using given
  have val:=independent_positive_gauges_preserve_uniqueness_of_the_real_affine_read_including_its_two_physical_normalizations H (fun e h=>(unique e).mp h) up up B cu
  have br:B=((a-1)*r*d,a⁻¹):=by
    rw [val];change (((a-1)*r*D)/u,u*a⁻¹/u)=((a-1)*r*(D/u),a⁻¹)
    apply Prod.ext <;> dsimp <;> field_simp [up.ne'] <;> ring
  have back:=actual_read_reverses orig
  have bv:-r*d∈H.originalCenteredAffineDomain l:=back.1
  have bp:H.originalCenteredAffinePhase l (-r*d)=phaseScale d⁻¹ z:=back.2.2
  refine ⟨oMark,r,d,a,rp,dp,gain,orig,br,axis,?_⟩
  intro A₀ c
  have neq:a-1≠0:=sub_ne_zero.mpr (ne_of_gt gain)
  have c₀:A₀=r*d:=by change B.1/(a-1)=r*d;rw [br];field_simp [neq]
  have norm(c':ℝ):(phaseScale c' z).1=o.point:=by cases h:(k y).1 <;> rfl
  have orig0:(H.originalCenteredAffinePhase l (-A₀)).1=o.point:=by
    simpa only [c₀,neg_mul] using (congrArg Prod.fst bp).trans (norm _)
  refine ⟨c₀,div_pos (Real.exp_pos _) dp,by simpa only [c₀,neg_mul] using bv,orig0,?_,?_⟩
  · intro A owned
    obtain ⟨hd,hv⟩:=H.restarting_the_original_maximal_geodesic_at_an_attained_positively_rescaled_physical_phase_keeps_its_exact_event_and_velocity_for_every_signed_time_of_the_restarted_geodesic z l r d dp orig.1 orig.2.2 (Real.exp (-w)*A-A₀) owned
    have cal:(Real.exp (-w)*A-A₀)/d+r=c*A:=by dsimp [c];rw [c₀];field_simp [dp.ne'];ring
    rw [cal] at hd hv
    refine ⟨hd,?_⟩
    have h:=congrArg (phaseScale d⁻¹) hv
    rw [twice,inv_mul_cancel₀ dp.ne',one] at h
    exact h.symm
  · intro A owned
    obtain ⟨hd,_⟩:=H.restarting_the_original_maximal_geodesic_at_an_attained_positively_rescaled_physical_phase_keeps_its_exact_event_and_velocity_for_every_signed_time_of_the_restarted_geodesic l z (-r*d) d⁻¹ (inv_pos.mpr dp) bv bp (c*A) owned
    have cal:(c*A)/d⁻¹+ -r*d=Real.exp (-w)*A-A₀:=by dsimp [c];rw [c₀];field_simp [dp.ne'];ring
    rwa [cal] at hd
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_ordinary_R20_matched_origin_and_every_true_positive_observer_normalization_put_the_whole_completed_axis_on_the_same_original_affine_ray_up_to_one_constant_positive_scale
