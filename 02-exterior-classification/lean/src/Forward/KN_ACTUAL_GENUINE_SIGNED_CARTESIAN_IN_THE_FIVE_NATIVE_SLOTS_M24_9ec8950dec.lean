import TOD2_FORWARD_KN_ACTUAL_FULL_KN_PENCIL_UNDER_ANY_DIAGONAL_SIGNS_HAS_EXACT_AXIAL_AND_MAGNETIC_PARITIES_M22
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_SPHERE_THETA_PHI_DYONIC_DENSITY_R3_M4
import TOD2_FORWARD_KN_ACTUAL_EIGHT_AXIS_SIGN_CHOICES_GIVE_A_CERTIFIED_NONOPPOSITE_CARTESIAN_FRAME_M23

/-! Compare the real shifted Cartesian two-form, not a spherical
coordinate surrogate. A signed orthogonal image has the transformed
tangent columns even at the two physical polar directions. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue Tod3.Recovery Tod3.SpinClifford
open scoped ContDiff Manifold Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
local notation "E" => SpaceTimeModel

theorem kn_actual_shifted_cartesian_faraday_pencil_evaluates_on_every_pair_of_true_sphere_tangent_vectors
    (P:Parameters) (Qe Qm R:ℝ) (R₀:0<R) (h:outer P-P.M<R)
    (x q t₁:SpaceModel) (xn:‖x‖=1) (n u b:Spatial)
    (N:WithLp.ofLp x=n) (U:WithLp.ofLp q=u) (V:WithLp.ofLp t₁=b)
    (du:spatialDot n u=0) (db:spatialDot n b=0) :
    let L:=actualSphereHomotopySpatialInclusion
    let y:=L (R • x)
    let v:=L (R • q)
    let w:=L (R • t₁)
    chartB (knActualCartesianWrittenFaraday P Qe Qm) y v w=
      knNativeDyonicPencil P.spin (R+P.M) Qe Qm n ((0,0),u) ((0,0),b) := by
  intro L y v w
  have A (x:SpaceModel) : knActualCartesianSpatialCL (L x)=x:=
    (kn_actual_shifted_Cartesian_spatial_projection_is_published (L x)).trans (by
      ext i
      rfl)
  have t (x:SpaceModel) : axisRead 0 (L x)=0:=rfl
  have nR:‖knActualCartesianSpatialCL y‖=R:=by
    rw [show knActualCartesianSpatialCL y=R • x from A _,
      norm_smul,Real.norm_eq_abs,abs_of_pos R₀,xn,mul_one]
  have Yn : WithLp.ofLp (originalActualEuclideanDirection (knActualCartesianSpatialCL y))=n:=by
    change WithLp.ofLp (‖knActualCartesianSpatialCL y‖⁻¹ • knActualCartesianSpatialCL y)=n
    rw [nR,show knActualCartesianSpatialCL y=R • x from A _,smul_smul,
      inv_mul_cancel₀ R₀.ne',one_smul,N]
  have span (x:SpaceModel) (w₀:Spatial) (Hx:WithLp.ofLp x=w₀) (D:spatialDot n w₀=0) :
      knActualShiftedCartesianBLSlots R⁻¹ n (axisRead 0 (L (R • x)))
        (WithLp.ofLp (knActualCartesianSpatialCL (L (R • x))))=((0,0),w₀) := by
    have C : WithLp.ofLp (knActualCartesianSpatialCL (L (R • x)))=(fun i=>R*w₀ i):=by
      rw [A,Hx.symm]
      rfl
    have D₀:spatialDot n (fun i=>R*w₀ i)=0:=by
      change (∑i:Ix3,n i*(R*w₀ i))=0
      calc
        _=R*∑i:Ix3,n i*w₀ i:=by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _=>by ring)
        _=0:=by rw [←show spatialDot n w₀=∑i:Ix3,n i*w₀ i from rfl,D,mul_zero]
    rw [C,t]
    unfold knActualShiftedCartesianBLSlots
    rw [D₀]
    apply congrArg (fun k:Spatial=>((0,0),k))
    funext i
    simp only [zero_mul,sub_zero]
    rw [←mul_assoc,inv_mul_cancel₀ R₀.ne',one_mul]
  let z:knActualShiftedFourCartesianOpen P:=⟨y,by change outer P-P.M<‖knActualCartesianSpatialCL y‖; rw [nR]; exact h⟩
  have A₀:=kn_actual_same_Cartesian_inverse_pulls_actual_Faraday_bilinear P Qe Qm z v w
  have B₀:=kn_actual_same_Cartesian_inverse_pulls_the_actual_Faraday_native_rows P Qe Qm z v w
  have C₀:chartB (knActualCartesianWrittenFaraday P Qe Qm) y v w=
      knActualCartesianFaradayNativeRows P Qe Qm y v w:=A₀.symm.trans B₀
  rw [C₀]
  unfold knActualCartesianFaradayNativeRows
  dsimp only
  rw [nR,Yn,show v=L (R • q) from rfl,
    show w=L (R • t₁) from rfl,span _ _ U du,span _ _ V db]


theorem kn_actual_three_diagonal_coframe_components_are_the_true_signed_model_vectors
    (u v w:ℝ) (x:SpaceModel):
    WithLp.ofLp (actualNativeCoframeVector (knActualThreeCartesianSigns u v w) x)=
      knActualSignedSpatialVector u v w (WithLp.ofLp x) := by
  let Q:=knActualThreeCartesianSigns u v w
  let D:=actualNativeCoframeVector Q
  have q:=actual_spatial_transfer_vector D x
  rw [actual_native_coframe_vector_writes_matrix] at q
  change Q.mulVec (WithLp.ofLp x)=WithLp.ofLp (D x) at q
  rw [show WithLp.ofLp (actualNativeCoframeVector (knActualThreeCartesianSigns u v w) x)=Q.mulVec (WithLp.ofLp x) from q.symm]
  unfold Q knActualThreeCartesianSigns
  funext i
  fin_cases i <;> simp [knActualSignedSpatialVector,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  
theorem kn_actual_real_signed_cartesian_sphere_density_is_the_entire_field_on_the_signed_original_angular_columns
    (P:Parameters) (Qe Qm R θ φ:ℝ) (R₀:0<R) (h:outer P-P.M<R)
    (a b c:ℝ) (ha:a=1∨a= -1) (hb:b=1∨b= -1) (hc:c=1∨c= -1)
    (dn:∀x,‖actualNativeCoframeVector (knActualThreeCartesianSigns a b c) x‖=‖x‖) :
    let D:=actualNativeCoframeVector (knActualThreeCartesianSigns a b c)
    let L:=actualSphereHomotopySpatialInclusion
    let y:=L (D (R • angularDirection θ φ))
    let v:=L (D (R • actualAngularThetaColumn θ φ))
    let w:=L (D (R • actualAngularPhiColumn θ φ))
    chartB (knActualCartesianWrittenFaraday P Qe Qm) y v w=
      knActualNativeDyonicPolarDensity (a*b*P.spin) (R+P.M) Qe (a*b*c*Qm) θ φ := by
  intro D L y v w
  let S:=knActualSignedSpatialVector a b c
  let n:=originalSpherePoint θ φ
  let u:=originalSphereVelocity θ φ 1 0
  let v₀:=originalSphereVelocity θ φ 0 1
  have N:WithLp.ofLp (angularDirection θ φ)=n:=rfl
  have U:WithLp.ofLp (actualAngularThetaColumn θ φ)=u:=by
    funext i
    fin_cases i <;> simp [actualAngularThetaColumn,u,originalSphereVelocity]
  have V:WithLp.ofLp (actualAngularPhiColumn θ φ)=v₀:=by
    funext i
    fin_cases i <;> simp [actualAngularPhiColumn,v₀,originalSphereVelocity]
  have du:spatialDot n u=0:=by
    unfold n u spatialDot originalSpherePoint originalSphereVelocity
    simp [Fin.sum_univ_three,-Real.sin_sq_add_cos_sq]
    linear_combination (Real.sin θ*Real.cos θ)*(Real.sin_sq_add_cos_sq φ)
  have dv:spatialDot n v₀=0:=by
    unfold n v₀ spatialDot originalSpherePoint originalSphereVelocity
    simp [Fin.sum_univ_three,-Real.sin_sq_add_cos_sq]
    ring
  have dot (e f:Spatial):spatialDot (S e) (S f)=spatialDot e f:=by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
    all_goals simp [S,knActualSignedSpatialVector,spatialDot,Fin.sum_univ_three]
  let l:=fun x:SpaceModel=>kn_actual_three_diagonal_coframe_components_are_the_true_signed_model_vectors a b c x
  have v₁:=kn_actual_shifted_cartesian_faraday_pencil_evaluates_on_every_pair_of_true_sphere_tangent_vectors P Qe Qm R R₀ h
    (D (angularDirection θ φ)) (D (actualAngularThetaColumn θ φ)) (D (actualAngularPhiColumn θ φ))
    ((dn _).trans (original_actual_angular_direction_is_unit θ φ)) (S n) (S u) (S v₀)
    ((l _).trans (congrArg S N)) ((l _).trans (congrArg S U)) ((l _).trans (congrArg S V)) ((dot n u).trans du) ((dot n v₀).trans dv)
  have v₂:=kn_actual_signed_axis_frame_preserves_full_electric_weight_and_reverses_magnetic_volume_by_its_actual_sign
    a b c ha hb hc P.spin (R+P.M) Qe Qm n ((0,0),u) ((0,0),v₀)
  change chartB _ (L (D (R • angularDirection θ φ))) (L (D (R • actualAngularThetaColumn θ φ))) (L (D (R • actualAngularPhiColumn θ φ)))=_
  rw [D.map_smul R (angularDirection θ φ),D.map_smul R (actualAngularThetaColumn θ φ),D.map_smul R (actualAngularPhiColumn θ φ)]
  apply (v₁.trans v₂).trans
  simp [knActualNativeDyonicPolarDensity,knActualNativeUnitPolarFluxDensity,knNativeDyonicPencil,n,u,v₀,smul_eq_mul]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_shifted_cartesian_faraday_pencil_evaluates_on_every_pair_of_true_sphere_tangent_vectors
#print axioms EMClassification.KNConverse.kn_actual_real_signed_cartesian_sphere_density_is_the_entire_field_on_the_signed_original_angular_columns
