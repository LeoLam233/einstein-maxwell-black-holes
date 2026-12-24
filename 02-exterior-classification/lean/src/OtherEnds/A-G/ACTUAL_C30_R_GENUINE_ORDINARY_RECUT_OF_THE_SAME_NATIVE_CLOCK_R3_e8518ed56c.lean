import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_ORDINARY_KILLING_STEP_PAYS_ITS_PHYSICAL_POSITIVE_CLOCK_AND_SIGNED_AFFINE_FLIGHT_TO_EVERY_NEARBY_RECEIVING_SECTION_R5
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_FINITE_PHYSICAL_GEODESIC_SEGMENT_CAN_BE_RECENTERED_AND_POSITIVELY_RESCALED_WITH_THE_EXACT_TRANSFORMED_DOMAIN_EVENT_AND_VELOCITY_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
/-- A sign change of a chart clock reverses its original parameter interval.  It is
the same metric geodesic, not a geodesic for a different time orientation. -/
theorem signed_nonzero_rescaling_of_a_native_launch_preserves_every_attained_event_with_its_correct_signed_time_and_physical_velocity
    (H:ClassificationInput (M:=M) (S:=S))(z:M×SpaceTimeModel)(r:ℝ)(rn:r≠0)(t:ℝ)
    (atTime:t∈H.originalCenteredAffineDomain z):
    t/r∈H.originalCenteredAffineDomain (phaseScale r z) ∧
      H.originalCenteredAffinePhase (phaseScale r z) (t/r)=phaseScale r (H.originalCenteredAffinePhase z t):=by
  obtain ⟨A,atA⟩:=atTime
  let ψ:=fun u:ℝ=>phaseScale r (A.path (r*u))
  have make(a b:ℝ)(inside:(0:ℝ)∈Ioo a b)(covers:t/r∈Ioo a b)(lands:∀v∈Ioo a b,r*v∈Ioo A.lo A.hi):
      t/r∈H.originalCenteredAffineDomain (phaseScale r z) ∧
      H.originalCenteredAffinePhase (phaseScale r z) (t/r)=phaseScale r (H.originalCenteredAffinePhase z t):=by
    have start:ψ 0=phaseScale r z:=by dsimp only [ψ];rw [mul_zero,A.start]
    let B:H.OriginalAffineCenteredNativePatch (phaseScale r z):=⟨a,b,inside,ψ,start,
       fun u hu=>(A.geo _ (lands u hu)).affine_scale⟩
    have bg:=(H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity (phaseScale r z)).2.2.2.1 B (show t/r∈Ioo B.lo B.hi from covers)
    have ag:=(H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z).2.2.2.1 A atA
    refine ⟨⟨B,covers⟩,bg.trans ?_⟩
    change phaseScale r (A.path (r*(t/r)))=phaseScale r (H.originalCenteredAffinePhase z t)
    rw [show r*(t/r)=t by field_simp,←ag]
  rcases lt_or_gt_of_ne rn with neg|pos
  · have inv:r⁻¹<0:=by
      by_contra! h
      have bad:=mul_nonpos_of_nonneg_of_nonpos h neg.le
      rw [inv_mul_cancel₀ rn] at bad
      norm_num at bad
    refine make (A.hi*r⁻¹) (A.lo*r⁻¹) ⟨mul_neg_of_pos_of_neg A.zero.2 inv,mul_pos_of_neg_of_neg A.zero.1 inv⟩ ?_ ?_
    · rw [div_eq_mul_inv];exact ⟨mul_lt_mul_of_neg_right atA.2 inv,mul_lt_mul_of_neg_right atA.1 inv⟩
    · rintro v ⟨left,right⟩
      rw [mul_comm r v]
      simpa only [Set.mem_Ioo,mul_assoc,inv_mul_cancel₀ rn,mul_one] using
        (show (A.lo*r⁻¹)*r<v*r ∧ v*r<(A.hi*r⁻¹)*r from
          ⟨mul_lt_mul_of_neg_right right neg,mul_lt_mul_of_neg_right left neg⟩)
  · have inv:0<r⁻¹:=inv_pos.mpr pos
    refine make (A.lo*r⁻¹) (A.hi*r⁻¹) ⟨mul_neg_of_neg_of_pos A.zero.1 inv,mul_pos A.zero.2 inv⟩ ?_ ?_
    · rw [div_eq_mul_inv];exact ⟨mul_lt_mul_of_pos_right atA.1 inv,mul_lt_mul_of_pos_right atA.2 inv⟩
    · rintro v ⟨left,right⟩
      rw [mul_comm r v]
      simpa only [Set.mem_Ioo,mul_assoc,inv_mul_cancel₀ rn,mul_one] using
        (show (A.lo*r⁻¹)*r<v*r ∧ v*r<(A.hi*r⁻¹)*r from
          ⟨mul_lt_mul_of_pos_right left pos,mul_lt_mul_of_pos_right right pos⟩)
end ClassificationInput

open ClassificationInput
/-- No sign convention for the native null time is imposed.  In particular n may
be the negative of its pairing with the chosen physical timelike observer. -/
theorem OriginalNormalizedSmoothNullLeafRoom.the_original_written_null_flow_between_arbitrary_nearby_ordinary_cuts_has_smooth_positive_receiving_speed_after_normalizing_at_each_end_even_when_the_native_clock_is_past_directed
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)(ord:p∈H.Hplus)
    (n:OriginalOneSheetWidePlane→ℝ)(smooth:ContDiffAt ℝ ∞ n 0)(nonzero:n 0≠0):
    let E:=OriginalOneSheetWidePlane;let D:=E×ℝ;let X:=D×ℝ;let J:=A.actualTimeAngleSweep
    let j:=fun v:E=>A.trueAffineExtendedRoom (v,0)
    let Z:=fun v:E=>phaseScale (n v)⁻¹ (phaseOut p (j v,fderiv ℝ j v (1,0)))
    let P:=fun e:E=>(A.read (H.flow.eval e.1 (J (0,e.2)))).2.1
    let src:=fun x:X=>(x.1.2,x.1.1.2)
    let dst:=fun x:X=>(x.2,P x.1.1)
    let u:=fun x:X=>H.stationaryPhase x.1.1.1 (Z (src x))
    let w:=fun x:X=>Z (dst x)
    ∃τ d:X→ℝ,ContDiffAt ℝ ∞ τ 0 ∧ ContDiffAt ℝ ∞ d 0 ∧
      ∀ᶠ x:X in 𝓝 0,0<d x ∧ τ x∈H.originalCenteredAffineDomain (u x) ∧
        H.originalCenteredAffinePhase (u x) (τ x)=phaseScale (d x) (w x):=by
  intro E D X J j Z P src dst u w
  let q:=fun v:E=>phaseOut p (j v,fderiv ℝ j v (1,0))
  let orig:=fun x:X=>H.stationaryPhase x.1.1.1 (q (src x))
  obtain ⟨τ,d,cs,ds,native⟩:=A.the_real_affine_flight_from_any_stationary_transported_native_ordinary_phase_to_an_arbitrary_nearby_recut_on_its_receiving_ray_has_jointly_smooth_signed_time_and_positive_speed_without_a_separate_transport_law ord
  obtain ⟨cent,_,full,_⟩:=A.the_velocity_of_the_same_true_stationary_translate_in_an_original_ordinary_room_is_its_own_strictly_positive_native_clock_speed_times_the_actual_receiving_written_phase ord
  have ps:ContDiffAt ℝ ∞ (fun z:D=>P z.1) 0:=full.snd
  have pc:ContDiffAt ℝ ∞ (fun x:X=>P x.1.1) 0:=ps.comp (f:=fun x:X=>x.1) (g:=fun d:D=>P d.1) 0 contDiff_fst.contDiffAt
  have pzero:P (0:E)=(0:ℝ×ℝ):=congrArg (fun q:E=>q.2) cent
  have dz:dst (0:X)=0:=by
    apply Prod.ext
    · rfl
    · exact pzero
  have sr:ContDiffAt ℝ ∞ src 0:=contDiff_fst.snd.contDiffAt.prodMk contDiff_fst.fst.snd.contDiffAt
  have dr:ContDiffAt ℝ ∞ dst 0:=contDiff_snd.contDiffAt.prodMk pc
  let a:=fun x:X=>n (src x);let b:=fun x:X=>n (dst x)
  have sa:ContDiffAt ℝ ∞ a 0:=smooth.comp (f:=src) (g:=n) 0 sr
  have sb:ContDiffAt ℝ ∞ b 0:=(show ContDiffAt ℝ ∞ n (dst 0) from dz.symm ▸ smooth).comp (f:=dst) (g:=n) 0 dr
  have na:a 0≠0:=nonzero
  have nb:b 0≠0:=by change n (dst 0)≠0;rw [dz];exact nonzero
  have bz:b 0=a 0:=congrArg n dz
  have ratio0:0<b 0/a 0:=by rw [bz,div_self na];exact zero_lt_one
  have positive:∀ᶠ x:X in 𝓝 0,0<b x/a x:=((sb.div sa na).continuousAt.tendsto).eventually (Ioi_mem_nhds ratio0)
  obtain ⟨_,scale,_⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
  refine ⟨fun x=>τ x*a x,fun x=>d x*(b x/a x),cs.mul sa,ds.mul (sb.div sa na),?_⟩
  filter_upwards [native,positive,sa.continuousAt.eventually_ne na,sb.continuousAt.eventually_ne nb] with x flight pos asrc btgt
  have uq:u x=phaseScale (a x)⁻¹ (orig x):=scale _ _ _
  have wp:w x=phaseScale (b x)⁻¹ (q (dst x)):=rfl
  obtain ⟨dom,fit⟩:=H.signed_nonzero_rescaling_of_a_native_launch_preserves_every_attained_event_with_its_correct_signed_time_and_physical_velocity (orig x) (a x)⁻¹ (inv_ne_zero asrc) (τ x) flight.2.1
  rw [div_eq_mul_inv,inv_inv,←uq] at dom fit
  refine ⟨mul_pos flight.1 pos,dom,fit.trans ?_⟩
  rw [flight.2.2,wp]
  change phaseScale (a x)⁻¹ (phaseScale (d x) (q (dst x)))=phaseScale (d x*(b x/a x)) (phaseScale (b x)⁻¹ (q (dst x)))
  have twice (k m:ℝ)(z:M×SpaceTimeModel):phaseScale k (phaseScale m z)=phaseScale (k*m) z:=by
    rcases z with ⟨atP,v⟩
    change (atP,k • (m • v))=(atP,(k*m) • v)
    rw [smul_smul]
  have eq:(a x)⁻¹*d x=(d x*(b x/a x))*(b x)⁻¹:=by field_simp [asrc,btgt] <;> ring
  rw [twice,twice,eq]
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.the_original_written_null_flow_between_arbitrary_nearby_ordinary_cuts_has_smooth_positive_receiving_speed_after_normalizing_at_each_end_even_when_the_native_clock_is_past_directed
