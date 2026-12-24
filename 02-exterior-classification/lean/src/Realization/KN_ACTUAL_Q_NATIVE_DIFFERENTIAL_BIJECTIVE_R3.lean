import TOD2_REALIZATION_KN_ACTUAL_NATIVE_Q_CANONICAL_PRODUCT_MAP_R2
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_PRODUCT_VELOCITY
import TOD2_REALIZATION_ACTUAL_EUCLIDEAN_OPEN_SUBTYPE_COLUMNS_R3

/-! The actual native q-chart map has the literal original five
time/radius/sphere derivative slots. Its derivative is a genuine
linear isomorphism, not a formal angular Jacobian. -/
namespace EMClassification.KNConverse
open Set Filter Function TopologicalSpace ConverseGlue
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel

theorem kn_actual_Q_ambient_sphere_scalar_has_real_directional_slots
    (z w:E) (Q:axisRead 2 z∈Ioo (-1:ℝ) 1) (i:Fin 3) :
    let f:=fun x:E=>knActualPositiveLatSphere (axisRead 2 x) (axisRead 3 x) i
    DifferentiableAt ℝ f z∧fderiv ℝ f z w=
      knActualPositiveLatVelocity (axisRead 2 z) (axisRead 3 z) (axisRead 2 w) (axisRead 3 w) i := by
  intro f
  have R0 := (kn_original_positive_latitude_radius_and_unit (axisRead 2 z) (axisRead 3 z) Q).1
  have R1 := (kn_original_positive_latitude_radius_and_unit (axisRead 2 z) (axisRead 3 z) Q).2.1
  have P : 0<1-(axisRead 2 z)^2 := R1 ▸ sq_pos_of_pos R0
  have S : DifferentiableAt ℝ (fun x:E=>knActualPositiveLatRadius (axisRead 2 x)) z := by
    unfold knActualPositiveLatRadius
    have r : DifferentiableAt ℝ (fun x:E=>1-(axisRead 2 x)^2) z :=
      (show DifferentiableAt ℝ (fun _:E=>(1:ℝ)) z from differentiableAt_const (1:ℝ)).sub
        ((axisRead 2).differentiableAt.pow 2)
    exact (Real.hasDerivAt_sqrt P.ne').differentiableAt.comp z r
  have C : DifferentiableAt ℝ (fun x:E=>Real.cos (axisRead 3 x)) z :=
    Real.differentiable_cos.differentiableAt.comp z (axisRead 3).differentiableAt
  have N : DifferentiableAt ℝ (fun x:E=>Real.sin (axisRead 3 x)) z :=
    Real.differentiable_sin.differentiableAt.comp z (axisRead 3).differentiableAt
  have D : DifferentiableAt ℝ f z := by
    fin_cases i
    · exact S.mul C
    · exact S.mul N
    · exact (axisRead 2).differentiableAt.neg
  refine ⟨D,?_⟩
  let c:=fun t:ℝ=>z+t • w
  have A : HasDerivAt c w 0 := by simpa [c] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add z
  have P0 := D.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) A (by simp [c])
  have L := kn_actual_positive_latitude_slots_have_true_first_derivatives
    (axisRead 2 z) (axisRead 3 z) (axisRead 2 w) (axisRead 3 w) Q i
  have P1 : HasDerivAt (f∘c)
      (knActualPositiveLatVelocity (axisRead 2 z) (axisRead 3 z) (axisRead 2 w) (axisRead 3 w) i) 0 := by
    apply L.congr_of_eventuallyEq
    filter_upwards with t
    change knActualPositiveLatSphere (axisRead 2 (z+t • w)) (axisRead 3 (z+t • w)) i=_
    simp [map_add,map_smul,smul_eq_mul]
  exact P0.unique P1

theorem kn_actual_native_Q_product_differential_has_its_own_true_five_slots (U:Opens ℝ) :
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀ (z:knActualNativeQRoom U) (w:TVec z),
      let f:=knActualNativeQProductMap U
      knActualNativeOpenVelocity U (f z) (mfderiv STModel STModel f z w)=
        ((axisRead 0 w,axisRead 1 w),
          knActualPositiveLatVelocity (axisRead 2 z.val) (axisRead 3 z.val) (axisRead 2 w) (axisRead 3 w)) := by
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀ (z:knActualNativeQRoom U) (w:TVec z),_
  intro z w f
  let V:=knActualNativeOpenVelocity U (f z) (mfderiv STModel STModel f z w)
  have F : MDifferentiableAt STModel STModel f z :=
    (kn_actual_Q_into_true_native_atlas_is_smooth U).contMDiffAt.mdifferentiableAt (by simp)
  have h (i:Fin 5) : knActualNativeObservable V.1.1 V.1.2 V.2 i=
      actualManifoldClockScalarDifferential (knGenuineProductObservations U i∘f) z w := by
    have D : MDifferentiableAt STModel RModel (knGenuineProductObservations U i) (f z) :=
      (kn_actual_open_product_observations_smooth_in_same_atlas U i).contMDiffAt.mdifferentiableAt (by simp)
    exact (kn_actual_full_open_velocity_reads_same_observations U _ _ i).trans
      (mfderiv_comp_apply z D F w).symm
  have t : V.1.1=axisRead 0 w := (h 0).trans
    (actual_euclidean_open_subtype_scalar_axes_have_literal_directional_rows (knActualNativeQRoom U) z w 0)
  have r : V.1.2=axisRead 1 w := (h 1).trans
    (actual_euclidean_open_subtype_scalar_axes_have_literal_directional_rows (knActualNativeQRoom U) z w 1)
  have n (i:Fin 3) : V.2 i=
      knActualPositiveLatVelocity (axisRead 2 z.val) (axisRead 3 z.val) (axisRead 2 w) (axisRead 3 w) i := by
    let g:=fun x:E=>knActualPositiveLatSphere (axisRead 2 x) (axisRead 3 x) i
    have ⟨G,Gd⟩:=kn_actual_Q_ambient_sphere_scalar_has_real_directional_slots z.val w z.property.2 i
    have gd : MDifferentiableAt STModel RModel g z.val := mdifferentiableAt_iff_differentiableAt.mpr G
    have sd : MDifferentiableAt STModel STModel (Subtype.val:knActualNativeQRoom U→E) z :=
      (contMDiff_subtype_val (I:=STModel) (n:=∞) (U:=knActualNativeQRoom U)).contMDiffAt.mdifferentiableAt (by simp)
    have h0 := h i.succ.succ
    change V.2 i=(show ℝ from mfderiv STModel RModel (g∘(Subtype.val:knActualNativeQRoom U→E)) z w) at h0
    have j : (show E→L[ℝ]ℝ from mfderiv STModel RModel g z.val)=fderiv ℝ g z.val := mfderiv_eq_fderiv
    have k := actual_euclidean_open_subtype_inclusion_derivative_is_true_identity (knActualNativeQRoom U) z w
    exact h0.trans ((mfderiv_comp_apply z gd sd w).trans
      ((congrArg₂ (fun (L:E→L[ℝ]ℝ) (v:E)=>L v) j k).trans Gd))
  exact Prod.ext (Prod.ext t r) (funext n)

theorem kn_actual_native_Q_product_differential_is_bijective (U:Opens ℝ) :
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀ z:knActualNativeQRoom U,Bijective (mfderiv STModel STModel (knActualNativeQProductMap U) z) := by
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀ z:knActualNativeQRoom U,Bijective (mfderiv STModel STModel (knActualNativeQProductMap U) z)
  intro z
  let f:=knActualNativeQProductMap U
  let L:E→L[ℝ]E:=mfderiv STModel STModel f z
  change Bijective L
  have I : Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro w W
    have H := kn_actual_native_Q_product_differential_has_its_own_true_five_slots U z w
    change knActualNativeOpenVelocity U (f z) (L w)=_ at H
    have W' : knActualNativeOpenVelocity U (f z) (L w)=0 :=
      (congrArg (fun v:E=>knActualNativeOpenVelocity U (f z) v) W).trans
        (map_zero (knActualNativeOpenVelocity U (f z)))
    have H' := H.symm.trans W'
    have ⟨D,Eφ⟩:=kn_actual_q_azimuth_native_rows_span_the_true_three_sphere_slots
      (axisRead 2 z.val) (axisRead 3 z.val) (axisRead 2 w) (axisRead 3 w) z.property.2
      (congrArg (fun v:KNModelVelocity=>v.2) H')
    have t :(axisRead 0 w)=0 := congrArg (fun v:KNModelVelocity=>v.1.1) H'
    have r :(axisRead 1 w)=0 := congrArg (fun v:KNModelVelocity=>v.1.2) H'
    apply PiLp.ext
    intro i
    fin_cases i
    · exact t
    · exact r
    · exact D
    · exact Eφ
  exact ⟨I,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) rfl).mp I⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_Q_ambient_sphere_scalar_has_real_directional_slots
#print axioms EMClassification.KNConverse.kn_actual_native_Q_product_differential_has_its_own_true_five_slots
#print axioms EMClassification.KNConverse.kn_actual_native_Q_product_differential_is_bijective
