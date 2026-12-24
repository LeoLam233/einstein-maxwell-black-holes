import TOD2_REALIZATION_MP_ACTUAL_EUCLIDEAN_FINITE_POLE_HARMONICITY_R3
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_FULL_MAXWELL_R13
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_ANGULAR_COULOMB_DENSITY_R10
import TOD2_REALIZATION_MP_ACTUAL_CARTESIAN_EXTERIOR_PHYSICAL_FARADAY_BILINEAR_R5
import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2

/-! The native Maxwell field and its native positive Hodge dual
have exactly the original potential's ordinary Cartesian flux.
No model charge is supplied as an independently chosen number. -/
namespace EMClassification.MPCenters
open Set Function Filter Tod3.Recovery Tod4 ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1710000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_same_Euclidean_harmonic_gradient_is_actual_original_gradient
    (P:MPCenters k) (x:SpaceModel) (X:∀j,WithLp.ofLp x≠P.center j) (i:Ix3) :
    normCutSpatialPartial P.mpActualSameEuclideanHarmonicDeviation x i=
      P.actualMPAmbientAxisGradient (WithLp.ofLp x) i := by
  let V:=P.mpActualSameEuclideanHarmonicDeviation
  let p:P.Exterior:=⟨WithLp.ofLp x,X⟩
  have Vt : ContDiffAt ℝ ∞ V x:=by
    have N:(x∉range P.mpActualEuclideanCenter):=by
      rintro ⟨j,h⟩
      exact X j (congrArg (fun u:SpaceModel=>WithLp.ofLp u) h.symm)
    obtain ⟨D,_⟩:=mp_actual_real_finite_pole_Euclidean_potential_is_same_harmonic P
    exact D.contDiffAt ((finite_range _).isClosed.isOpen_compl.mem_nhds N)
  let q:=fun t:ℝ=>x+t • endUnitAxis i
  have D : HasDerivAt q (endUnitAxis i) 0:=by
    simpa only [q,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (endUnitAxis i)).const_add x
  have q0 : q 0=x:=by simp [q]
  have G := (((Vt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 D q0.symm).const_add 1)
  have H := P.actualMPAmbientAxisGradient_reads_true_first p i
  have Eq : (fun t=>P.actualMPAmbientH (p.val+t • mpPhysicalAxis i))=
      (fun t=>1+V (q t)):=by
    funext t
    have R : p.val+t • mpPhysicalAxis i=WithLp.ofLp (q t):=by
      ext j
      change x j+t*mpPhysicalAxis i j=x j+t*endUnitAxis i j
      have e:mpPhysicalAxis i j=endUnitAxis i j:=by fin_cases i <;> fin_cases j <;> rfl
      rw [e]
    rw [R,mp_actual_Euclidean_label_exactly_reads_same_original_harmonic P (q t)]
  have W := Eq ▸ H
  exact G.unique W

theorem mp_actual_same_native_positive_dual_is_real_harmonic_gradient_flux
    (P:MPCenters k) (z:P.actualMPExteriorOpen) :
    physicalPointDual (P.actualMPFullNativeMetric z.val) (P.actualMPFullNativeFaraday z.val) 1=
      actualSpatialPotentialFluxTwo P.mpActualSameEuclideanHarmonicDeviation z.val := by
  let g:=P.actualMPFullNativeMetric
  let F:=P.actualMPFullNativeFaraday
  let s:=actualSingleCoulombSpatialProjection z.val
  have Z : WithLp.ofLp s=normMPNativeSpatialProjection z.val:=by ext i; rfl
  have X : ∀i,WithLp.ofLp s≠P.center i:=by
    rw [Z]
    exact P.actual_mp_exterior_in_original_spatial_model z
  let H:=P.actualMPFullNativeH z.val
  let u:=P.actualMPAmbientAxisGradient (normMPNativeSpatialProjection z.val)
  have H0 : H≠0:=(P.actualMPAmbientH_pos _).ne'
  have f : F z.val=mpStaticNativeFaraday H u:=by
    rw [norm_MP_static_actual_log_electric_matches_Native]
    rfl
  have D := norm_MP_native_hodge_exact_flux_from_same_metric g F z.val H H0 u rfl f
  ext i j
  rw [physicalPointDual_eq_coord,one_mul,D]
  unfold actualSpatialPotentialFluxTwo
  congr 2
  funext i
  exact (congrArg (fun y:Spatial=>P.actualMPAmbientAxisGradient y i) Z).symm.trans
    (P.mp_actual_same_Euclidean_harmonic_gradient_is_actual_original_gradient s X i).symm

theorem mp_actual_same_native_F_has_zero_two_spatial_polar_columns
    (P:MPCenters k) (z:P.actualMPExteriorOpen) (u v:SpaceModel) :
    chartB P.actualMPFullNativeFaraday z.val (actualSphereHomotopySpatialInclusion u)
      (actualSphereHomotopySpatialInclusion v)=0 := by
  rw [P.actual_mp_cartesian_original_Faraday_bilinear]
  have Z (u:SpaceModel):axisRead 0 (actualSphereHomotopySpatialInclusion u)=0:=rfl
  rw [Z,Z]
  simp [MPCenters.maxwell]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_same_Euclidean_harmonic_gradient_is_actual_original_gradient
#print axioms EMClassification.MPCenters.mp_actual_same_native_positive_dual_is_real_harmonic_gradient_flux
#print axioms EMClassification.MPCenters.mp_actual_same_native_F_has_zero_two_spatial_polar_columns
