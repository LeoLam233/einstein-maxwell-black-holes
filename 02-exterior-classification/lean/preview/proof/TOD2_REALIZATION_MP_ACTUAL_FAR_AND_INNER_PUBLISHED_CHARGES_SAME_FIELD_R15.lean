import TOD2_REALIZATION_MP_ACTUAL_PHYSICAL_TWO_CHARGES_READ_SAME_NATIVE_SPHERE_R12
import TOD2_REALIZATION_MP_ACTUAL_ONE_NATIVE_CARTESIAN_DUAL_ON_SAME_DOC_R4

/-! The actual far and every original labeled inner electric charge
are read through the one globally oriented original field. -/
namespace EMClassification.MPCenters
open Set Function Filter MeasureTheory Metric Topology TopologicalSpace ConverseGlue Tod3.Recovery Tod4
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2250000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_same_original_whole_flux_pays_published_far_and_each_inner_charge
    (P:MPCenters k) (H:ClassificationInput (M:=M) (S:=S))
    (f:P.actualMPExteriorOpen→M) (h:Topology.IsOpenEmbedding f) (HD:H.outside=range f)
    (J:P.actualMPExteriorOpen→E≃L[ℝ]E)
    (g:∀x u v,H.g (f x) (J x u) (J x v)=P.actualMPManifoldExteriorMetric x u v)
    (F:∀x u v,H.F (f x) (J x u) (J x v)=P.actualMPManifoldExteriorFaraday x u v)
    (C:ChartDiffeo H.outside (MPregion P))
    (Z:∀x:P.actualMPExteriorOpen,C.toFun (f x)=x.val∧C.invFun x.val=f x)
    (D:∀x:P.actualMPExteriorOpen,∀u:E,(mfderiv STModel STModel C.toFun (f x) (J x u):E)=u)
    (D':∀x:P.actualMPExteriorOpen,∀u:E,(mfderiv STModel STModel C.invFun x.val u:E)=J x u)
    (mark:∀x:SpaceModel,H.selectedEnd.R₀<‖x‖→∃w:P.Exterior,w.val=WithLp.ofLp x∧
      H.selectedEnd.ι x=f (P.mpActualOriginalNativeCartesianStationaryProduct (0,w))) :
    ∃B:MetricField M,ChargesFrom H B (∑i:Fin k,P.mass i) 0∧MPPhysicalCenterCharges H P 0 C B := by
  classical
  let L:=actualSphereHomotopySpatialInclusion
  let B:=originalNativeCartesianAmbientDual C.toFun P.actualMPFullNativeMetric P.actualMPFullNativeFaraday
  obtain ⟨BD,BR⟩:=P.mp_actual_same_original_native_hodge_serves_the_entire_true_DOC H f h HD J g F C
    (fun x=>(Z x).1) D
  obtain ⟨R,R0,O⟩:=P.mp_actual_large_native_spheres_enclose_all_same_original_poles
  refine ⟨B,⟨BD,max H.R R,le_max_left _ _,?_⟩,?_⟩
  · intro r X
    have rR:R<r:=(le_max_right _ _).trans_lt X
    have r0:0<r:=R0.trans rR
    have rH:H.R<r:=(le_max_left _ _).trans_lt X
    obtain ⟨HR,LR⟩:=O r rR
    have N (θ φ:ℝ): ‖r • angularDirection θ φ‖=r:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos r0,original_actual_angular_direction_is_unit,mul_one]
    have inR (θ φ:ℝ): L ((0:SpaceModel)+r • angularDirection θ φ)∈MPregion P:=by
      rw [zero_add]
      exact LR _ (N θ φ)
    have M (θ φ:ℝ):H.selectedEnd.ι (r • angularDirection θ φ)=
        C.invFun (L ((0:SpaceModel)+r • angularDirection θ φ)):=by
      let x:=r • angularDirection θ φ
      have X₀:H.selectedEnd.R₀<‖x‖:=by rw [N θ φ]; exact H.beyond_original_radius.trans rH
      obtain ⟨w,W,Y⟩:=mark x X₀
      let z:=P.mpActualOriginalNativeCartesianStationaryProduct (0,w)
      change H.selectedEnd.ι x=C.invFun (L (0+x))
      rw [zero_add,mp_actual_true_spatial_insertion_reads_same_selected_cartesian P x w W,(Z z).2]
      exact Y
    have Q := P.mp_actual_target_same_two_charge_values_on_a_genuinely_marked_sphere H f J F B BR C
      (fun x=>(Z x).2) D' H.selectedEnd.ι 0 r r0 (fun i=>(HR i).ne.symm) inR M
    have Rsum : (∑i:Fin k,if ‖(0:SpaceModel)-P.mpActualEuclideanCenter i‖<r then P.mass i else 0)=∑i:Fin k,P.mass i:=by
      apply Finset.sum_congr rfl
      intro i _
      simp only [ite_eq_left (HR i)]
    simpa only [Rsum,Real.cos_zero,Real.sin_zero,one_mul,mul_one,mul_zero] using Q
  · obtain ⟨δ,d0,W⟩:=P.mp_actual_small_labelled_native_spheres_are_same_and_disjoint_from_other_poles
    intro i
    refine ⟨δ,d0,?_⟩
    intro r r0 rδ
    obtain ⟨inX,sep,S₀⟩:=W i r r0 rδ
    let c:=P.mpActualEuclideanCenter i
    let ι:=C.invFun∘MPCenterSphereChart P i
    have N (θ φ:ℝ): ‖r • angularDirection θ φ‖=r:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos r0,original_actual_angular_direction_is_unit,mul_one]
    have inR (θ φ:ℝ): L (c+r • angularDirection θ φ)∈MPregion P:=by
      rw [←mp_actual_true_target_center_sphere_is_same_spatial_chart]
      exact inX _ (N θ φ)
    have M (θ φ:ℝ):ι (r • angularDirection θ φ)=
        C.invFun (L (c+r • angularDirection θ φ)):=
      congrArg C.invFun (mp_actual_true_target_center_sphere_is_same_spatial_chart P i _)
    obtain ⟨Q,J₀⟩:=P.mp_actual_target_same_two_charge_values_on_a_genuinely_marked_sphere H f J F B BR C
      (fun x=>(Z x).2) D' ι c r r0 sep inR M
    have K : (∑j:Fin k,if ‖c-P.mpActualEuclideanCenter j‖<r then P.mass j else 0)=P.mass i:=by
      simp only [c,S₀,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact ⟨inX,by simpa only [K,Real.cos_zero,mul_one] using Q,
      by simpa only [Real.sin_zero,mul_zero] using J₀⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_same_original_whole_flux_pays_published_far_and_each_inner_charge
