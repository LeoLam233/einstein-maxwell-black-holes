
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_SPHERE_THETA_PHI_DYONIC_DENSITY_R3_M4
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_HODGE_GLOBAL_EVEN_AT_POLES_R4_M4
import TOD2_REALIZATION_ACTUAL_COVARIANT_SAME_EUCLIDEAN_CHART_BOTH_PULLS_M5
import TOD2_REALIZATION_ACTUAL_COORDINATE_SPHERE_FLUX_FROM_SAME_NATIVE_CHART_R9

/-! The two signed original KN charges are the integrals on the
same physical marked spheres of the original dyonic F and its star. -/
namespace EMClassification.KNConverse
open Set Function Filter Topology TopologicalSpace ConverseGlue Tod4 MPCenters
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

set_option backward.isDefEq.respectTransparency false in
theorem kn_actual_same_original_selected_end_carries_the_physical_charge_pair
    (P:Parameters) (Qe Qm R:ℝ) (H:ClassificationInput (M:=M) (S:=S))
    (f:knActualShiftedFourCartesianOpen P→M) (I:IsOpenEmbedding f) (Hout:H.outside=range f)
    (C:ChartDiffeo (range f) (knActualShiftedFourCartesianOpen P:Set E))
    (J:knActualShiftedFourCartesianOpen P→E≃L[ℝ]E)
    (C₀:∀z:knActualShiftedFourCartesianOpen P,C.toFun (f z)=z.val∧C.invFun z.val=f z)
    (C₁:∀z:knActualShiftedFourCartesianOpen P,∀u:E,(mfderiv STModel STModel C.invFun z.val u:E)=J z u)
    (G:∀z u v,H.g (f z) (J z u) (J z v)=chartB (knActualCompactWrittenMetric P) z.val u v)
    (F:∀z u v,H.F (f z) (J z u) (J z v)=chartB (knActualCartesianWrittenFaraday P Qe Qm) z.val u v)
    (M₀:∀x:SpaceModel,R<‖x‖→∃z:knActualShiftedFourCartesianOpen P,
      z.val=originalActualAffineCartesianTimeSlice 0 x∧H.selectedEnd.ι x=f z) :
    OriginalCharges H Qe Qm := by
  let U:=knActualShiftedFourCartesianOpen P
  let g:=knActualCompactWrittenMetric P
  let A:=knActualCartesianWrittenFaraday P Qe Qm
  let B:=knActualCartesianWrittenFaraday P (-Qm) Qe
  let W:=originalNativeCartesianAmbientDual C.toFun g A
  have j (z:U) (u:E):(mfderiv STModel STModel C.toFun (f z) (J z u):E)=u:=
    original_actual_native_chart_reciprocal_derivative_from_same_inverse U f I C C₀ J C₁ z u
  have j' (z:U) (u:E):(mfderiv STModel STModel C.toFun (f z) u:E)=(J z).symm u:=
    (congrArg (fun w:E=>(mfderiv STModel STModel C.toFun (f z) w:E)) ((J z).apply_symm_apply u).symm).trans
      (j z ((J z).symm u))
  have rG := (original_actual_covariant_native_chart_both_tensor_readbacks U f I C C₀ J C₁ H.g g G).1
  obtain ⟨rF,FF⟩ := original_actual_covariant_native_chart_both_tensor_readbacks U f I C C₀ J C₁ H.F A F
  have dual : ActualDualOn (range f) H.g H.F W:=
    original_same_native_cartesian_pullback_recognizes_true_ambient_dual (range f) I.isOpen_range C.toFun C.smooth
      (by rintro _ ⟨z,rfl⟩
          change Bijective (fun u:E=>(mfderiv STModel STModel C.toFun (f z) u:E))
          rw [funext (j' z)]
          exact (J z).symm.bijective)
      H.g H.F H.lorentz g A
      (by rintro x ⟨z,rfl⟩; rw [(C₀ z).1]; exact kn_actual_same_Cartesian_written_metric_true_det_negative P z)
      rG rF
  have rW (z:U) (u v:E):W (f z) (J z u) (J z v)=chartB B z.val u v:=by
    let S₀ : Cov2 := fun w=>physicalPointDual (g w) (A w) 1
    have K:=kn_actual_same_Cartesian_Faraday_physical_dual_rotates_both_charges_everywhere P Qe Qm z
    exact (original_native_cartesian_ambient_dual_pair C.toFun g A (f z) (J z u) (J z v)).trans
      ((congrArg₂ (fun a b:E=>chartB S₀ (C.toFun (f z)) a b) (j z u) (j z v)).trans
        ((congrArg (fun w:E=>chartB S₀ w u v) (C₀ z).1).trans
          (congrArg (fun A:FourMatrix=>chartB (fun _=>A) z.val u v) K)))
  have WW := (original_actual_covariant_native_chart_both_tensor_readbacks U f I C C₀ J C₁ W B rW).2
  refine ⟨W,Hout.symm ▸ dual,max H.R (max R (max 1 (outer P-P.M))),le_max_left _ _,?_⟩
  intro r Z
  have R₀:R<r:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt Z
  have r₀:0<r:=zero_lt_one.trans (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _) |>.trans_lt Z)
  have rr:outer P-P.M<r:=(((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt Z
  let L:=actualSphereHomotopySpatialInclusion
  have n (θ φ:ℝ):‖r • angularDirection θ φ‖=r:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos r₀,original_actual_angular_direction_is_unit,mul_one]
  have E₀ (x:SpaceModel):originalActualAffineCartesianTimeSlice 0 x=L x:=by
    ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [originalActualAffineCartesianTimeSlice,zero_smul,zero_add]
      change (mpActualEuclideanAssembleSpatialCL x) 0=0
      exact (congrArg (axisRead 0) (mp_actual_Euclidean_assemble_same_spatial_rows x)).trans
        (actual_mp_assemble_cartesian_reads_both_true_coordinates (0,WithLp.ofLp x)).1
    · change (originalActualAffineCartesianTimeSlice 0 x) j.succ=x j
      exact congrArg (fun v:SpaceModel=>v j) (kn_actual_cartesian_projection_of_same_axes 0 x j).2.2
  have inside (θ φ:ℝ) : L ((0:SpaceModel)+r • angularDirection θ φ)∈U:=by
    rw [zero_add,←E₀]
    change outer P-P.M<‖knActualCartesianSpatialCL (originalActualAffineCartesianTimeSlice 0 _)‖
    rw [(kn_actual_cartesian_projection_of_same_axes 0 _ 0).2.2,n]
    exact rr
  have marked (θ φ:ℝ) : H.selectedEnd.ι (r • angularDirection θ φ)=
      C.invFun (L ((0:SpaceModel)+r • angularDirection θ φ)):=by
    obtain ⟨y,Y,Y₀⟩:=M₀ (r • angularDirection θ φ) (by rw [n];exact R₀)
    rw [zero_add,←E₀,←Y,(C₀ y).2]
    exact Y₀
  have h (B₀:MetricField M) (qe qm:ℝ) (D:∀z∈(U:Set E),∀u v:E,
      B₀ (C.invFun z) (mfderiv STModel STModel C.invFun z u)
        (mfderiv STModel STModel C.invFun z v)=chartB (knActualCartesianWrittenFaraday P qe qm) z u v):
      coordinateSphereFlux B₀ H.selectedEnd.ι r=qm:=by
    have JJ:=original_same_native_coordinate_sphere_flux_reads_both_actual_angular_columns
      U U.isOpen C.invFun C.inv_smooth B₀ (knActualCartesianWrittenFaraday P qe qm)
      D H.selectedEnd.ι r 0 inside marked
    simp only [zero_add] at JJ
    simp_rw [kn_actual_native_Cartesian_sphere_reads_dyonic_polar_density P qe qm r _ _ r₀ rr] at JJ
    exact JJ.trans (kn_actual_same_native_dyonic_polar_density_flux P.spin (r+P.M) qe qm (add_pos r₀ P.mass_pos))
  exact ⟨h W (-Qm) Qe WW,h H.F Qe Qm FF⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_original_selected_end_carries_the_physical_charge_pair
