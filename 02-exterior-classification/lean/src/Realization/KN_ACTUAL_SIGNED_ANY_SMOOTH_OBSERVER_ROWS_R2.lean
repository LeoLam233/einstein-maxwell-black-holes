import TOD2_REALIZATION_KN_ACTUAL_CUSTOM_NATIVE_OBSERVER_TRUE_VELOCITY_R2
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_OBSERVER_RADIAL_CURVE_R3
import TOD2_REALIZATION_KN_ACTUAL_FULL_NATIVE_OBSERVATIONS_SMOOTH_R6

/-! On a true signed KN band an arbitrary smooth physical set of
time/radius/axial rows is realized by one smooth joint family
entirely inside that same band. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
local notation "E" => SpaceTimeModel

theorem kn_actual_original_signed_band_smooth_rows_have_one_continuous_observer
    (lo hi:ℝ) :
    let U:=knSignedOpenRadial lo hi
    let X:=KNTrueOpenProduct U
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀(c b a:X→ℝ),ContMDiff STModel RModel ∞ c→ContMDiff STModel RModel ∞ b→
      ContMDiff STModel RModel ∞ a→
      ∃V:(x:X)→TVec x,ContinuousDirection V∧
        ∀x:X,knActualNativeOpenVelocity U x (V x)=
          ((c x,b x),fun j=>a x*actualAxisTangent x.2.2.val j) := by
  intro U X
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀(c b a:X→ℝ),_
  intro c b a C B A
  let I:=RModel.prod STModel
  let q:=fun z:ℝ×X=>(z.2.2.1.val,-(b z.2*z.1))
  let f:=fun z:ℝ×X=>knActualSignedObserverRadius lo hi 1 (q z).1 (q z).2
  have Fp (z:ℝ×X):f z∈U := kn_actual_signed_observer_radius_remains_in_exact_original_open_band
    lo hi 1 (q z).1 (q z).2 z.2.2.1.property (by norm_num)
  have qC : ContMDiff I (modelWithCornersSelf ℝ (ℝ×ℝ)) ∞ q := by
    have R : ContMDiff STModel RModel ∞ (fun x:X=>x.2.1.val):=
      kn_actual_open_product_observations_smooth_in_same_atlas U 1
    have S : ContMDiff I RModel ∞ (fun z:ℝ×X=>b z.2):=B.comp contMDiff_snd
    have T : ContMDiff I RModel ∞ (fun z:ℝ×X=>z.1):=contMDiff_fst
    exact (R.comp contMDiff_snd).prodMk_space (S.mul T).neg
  have FC : ContMDiff I RModel ∞ f := by
    intro z
    exact (kn_actual_signed_observer_radius_is_jointly_smooth_inside_original_band
      lo hi 1 (q z).1 (q z).2 z.2.2.1.property).contMDiffAt.comp z qC.contMDiffAt
  have f0 (x:X) : f (0,x)=x.2.1.val := by
    change knActualSignedObserverRadius lo hi 1 x.2.1.val (-(b x*0))=_
    rw [mul_zero,neg_zero]
    exact (kn_actual_signed_observer_radius_has_the_same_true_radial_derivative
      lo hi 1 _ x.2.1.property).1
  have d (x:X):HasDerivAt (fun t:ℝ=>f (t,x)) (b x) 0 := by
    have a₀ : HasDerivAt (fun t:ℝ=> -(b x*t)) (-b x) 0 := by
      rw [show (fun t:ℝ=> -(b x*t)) = (-(fun t:ℝ=>b x*t)) by rfl]
      have L : HasDerivAt (fun t:ℝ=>b x*t) (b x) 0 := by
        simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul (b x)
      exact L.neg
    have R:= (kn_actual_signed_observer_radius_has_the_same_true_radial_derivative
      lo hi 1 _ x.2.1.property).2
    have G:=R.comp_of_eq 0 a₀ (by simp)
    apply G.congr_deriv
    ring
  obtain ⟨VH,Vw⟩:=kn_actual_native_custom_physical_observer_has_continuous_direction_and_exact_rows
    U c b a f Fp C A FC f0 d
  exact ⟨_,VH,Vw⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_signed_band_smooth_rows_have_one_continuous_observer
