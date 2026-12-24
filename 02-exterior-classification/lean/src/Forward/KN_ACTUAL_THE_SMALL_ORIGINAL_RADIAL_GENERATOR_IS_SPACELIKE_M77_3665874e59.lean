import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_ERNST_AND_SECOND_RADIAL_POTENTIAL_DESCEND_TO_THE_PHYSICAL_ORBIT_ON_EVERY_SECTION_AND_THEIR_OWN_HARMONIC_OUTER_TAIL_AUTOMATICALLY_ESCAPES_M73
import TOD2_REALIZATION_ACTUAL_SAME_FUTURE_CAUSAL_PAIRING_NONPOSITIVE
import GEODESIC_ACTUAL_CHART_CONE_R2
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric RestHarmonic Tod4 ConverseGlue
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_stationary_original_ernst_sublevel_lifts_its_preconnected_orbit_band_and_every_low_point_to_the_whole_physical_DOC_in_its_true_registered_product
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (s:ℝ):
    let p:=knActualPhysicalOriginalRadialPotential H D
    let P:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
    IsPreconnected {x|p x<s} → (∃x,p x<s) →
    IsPreconnected {z:M|z∈H.outside ∧ P z<s} ∧ ∃z∈H.outside,P z<s:=by
  intro p P orbit low
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let f:=fun a:ℝ×OrbitSpace H.flow H.outside=>(D.product a).val
  have fc:Continuous f:=continuous_subtype_val.comp D.productSmooth.continuous
  have r(t:ℝ) (q:OrbitSpace H.flow H.outside):P (f (t,q))=p q:=by
    have a:=kn_actual_the_same_real_second_potential_is_read_on_every_representative_of_the_original_orbit_without_any_boundedness_or_smoothness_of_the_section_clock H D (D.product (t,q))
    rw [D.orbit] at a
    exact a.symm
  let W: Set (ℝ×OrbitSpace H.flow H.outside):= (univ:Set ℝ) ×ˢ {x|p x<s}
  have wpc:IsPreconnected W:=isPreconnected_univ.prod orbit
  have exactDomain:f '' W={z:M|z∈H.outside ∧ P z<s}:=by
    ext z
    constructor
    · rintro ⟨⟨t,q⟩,h,rfl⟩
      exact ⟨(D.product (t,q)).property,(r t q).symm ▸ h.2⟩
    · rintro ⟨hz,hl⟩
      let Z:H.actualOutsideOpen:=⟨z,hz⟩
      let u:=D.product.symm Z
      have eq:D.product u=Z:=D.product.apply_symm_apply _
      have zf:f u=z:=congrArg Subtype.val eq
      have h:p u.2<s:=by rw [←r u.1 u.2]; exact zf.symm ▸ hl
      exact ⟨u,⟨mem_univ _,h⟩,zf⟩
  refine ⟨?_,?_⟩
  · rw [←exactDomain]
    exact wpc.image f fc.continuousOn
  · obtain ⟨q,hq⟩:=low
    exact ⟨f (0,q),(D.product (0,q)).property,(r 0 q).symm ▸ hq⟩

theorem kn_actual_on_a_connected_genuine_spacetime_band_one_signed_native_timelike_gradient_suffices_to_fix_the_entire_original_future_cone_globally_without_identifying_the_stationary_time_field_with_its_orientation
    (H:ClassificationInput (M:=M) (S:=S)) (O:Set M) (op:IsPreconnected O)
    (L:(x:M)→TVec x→L[ℝ]ℝ) (C:ContinuousOn (fun x=>L x (H.timeDirection x)) O)
    (dual:∀x∈O,∃w:TVec x,(∀v,L x v=H.g x w v) ∧ H.g x w w<0):
    (∀x∈O,∀v,FutureTimelike H.g H.timeDirection x v→0<L x v) ∨
      (∀x∈O,∀v,FutureTimelike H.g H.timeDirection x v→L x v<0):=by
  let V:=H.timeDirection
  have r(x:M) (hx:x∈O):
      L x (V x)≠0 ∧ ∀v,FutureTimelike H.g V x v→(L x v<0↔L x (V x)<0) ∧ L x v≠0:=by
    obtain ⟨w,law,neg⟩:=dual x hx
    have wn:w≠0:=fun z=>by rw [z,map_zero] at neg;exact (lt_irrefl _ neg)
    have nn(v:TVec x) (h:H.g x v v<0):L x v≠0:=by
      intro eq
      rw [law] at eq
      exact (not_le_of_gt h) (actualLorentz_causalPerp_nonnegative H.g H.lorentz x w v wn neg.le eq)
    refine ⟨nn _ (H.timelike_direction x),?_⟩
    intro v Vv
    obtain ⟨A,form⟩:=H.lorentz x
    have cone (G:SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ) (A₀:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
        (R:∀u v,G u v= -(A₀ u 0*A₀ v 0)+∑j:Ix3,A₀ u j.succ*A₀ v j.succ)
        (o z t:SpaceTimeModel) (oo:G o o<0) (zz:G z z<0) (zo:G z o<0) (tz:t≠0) (tt:G t t≤0):
        G t z<0↔G t o<0:=by
      have ee:=(actual_lorentz_same_future_observers_can_be_interpolated G A₀ R o z oo zz zo 1 zero_le_one le_rfl).2 t tz tt
      simpa only [sub_self,zero_smul,one_smul,zero_add] using ee
    refine ⟨?_,nn _ Vv.1⟩
    rw [law v,law (V x)]
    exact cone (H.g x) A form (V x) v w (H.timelike_direction x) Vv.1 Vv.2 wn neg.le
  by_cases some:∃x∈O,L x (V x)<0
  · obtain ⟨z,hz,neg⟩:=some
    right
    intro x hx v hv
    apply ((r x hx).2 v hv).1.mpr
    by_contra! non
    obtain ⟨y,hy,eq⟩:=op.intermediate_value hz hx C (show (0:ℝ)∈Icc _ _ from ⟨neg.le,non⟩)
    exact (r y hy).1 eq
  · left
    intro x hx v hv
    have h:=((r x hx).2 v hv)
    exact lt_of_le_of_ne (le_of_not_gt (fun z=>some ⟨x,hx,h.1.mp z⟩)) h.2.symm

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_stationary_original_ernst_sublevel_lifts_its_preconnected_orbit_band_and_every_low_point_to_the_whole_physical_DOC_in_its_true_registered_product
#print axioms EMClassification.Tod3.Recovery.kn_actual_on_a_connected_genuine_spacetime_band_one_signed_native_timelike_gradient_suffices_to_fix_the_entire_original_future_cone_globally_without_identifying_the_stationary_time_field_with_its_orientation
