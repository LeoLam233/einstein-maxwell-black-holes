import TOD2_REALIZATION_MP_ACTUAL_SAME_MARKED_AMBIENT_ORBIT_INNER_ENDS_R4
import TOD2_FORWARD_MP_ACTUAL_SELECTED_ORIGINAL_CHART_SUPPLIES_OWN_SMOOTH_CLOCK_M1
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_ANGULAR_SPHERES_KEEP_ALL_LABELS_R11

/-! Forward topology for any genuine MP matching chart, rather than the
explicit reverse-model flow. The split-off real clock proves both
injectivity and continuity of the quotient identification, and the
homeomorphism evaluates to exactly the marked Cartesian space point. -/
namespace EMClassification.MPCenters
open Set Filter Function Topology Metric ConverseGlue GeodesicPath Tod3.Recovery KNConverse
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_native_clock_plus_spatial_projection_is_the_same_vector (z:E) :
    z 0 • eAxis 0+actualSphereHomotopySpatialInclusion (actualSingleCoulombSpatialProjection z)=z := by
  ext i
  fin_cases i
  · change z 0*(1:ℝ)+0=z 0;ring
  · change z 0*(0:ℝ)+z 1=z 1;ring
  · change z 0*(0:ℝ)+z 2=z 2;ring
  · change z 0*(0:ℝ)+z 3=z 3;ring

theorem mp_actual_affine_stationary_chart_identifies_every_true_orbit_with_the_marked_spatial_point
    (H:ClassificationInput (M:=M) (S:=S)) (P:MPCenters k) (α:ℝ) (α0:α≠0)
    (C:ChartDiffeo H.outside (MPregion P))
    (flow:∀(t:ℝ) (x:M),x∈H.outside→C.toFun (H.flow.eval t x)=C.toFun x+(t/α) • eAxis 0) :
    ∃e:OrbitSpace H.flow H.outside≃ₜActualMPOriginalCartesianPunctures P.mpActualEuclideanCenter,
      ∀x:H.outside,(e (Quotient.mk (orbitSetoid H.flow H.outside) x)).val=
         actualSingleCoulombSpatialProjection (C.toFun x.val) := by
  let Z:=ActualMPOriginalCartesianPunctures P.mpActualEuclideanCenter
  let Q:=Quotient.mk (orbitSetoid H.flow H.outside)
  let L:=actualSphereHomotopySpatialInclusion
  let π:=actualSingleCoulombSpatialProjection
  have good (x:H.outside) (j:Fin k):π (C.toFun x.val)≠P.mpActualEuclideanCenter j:=by
    intro eq
    exact (C.mapsTo x.property j) (congrArg (fun t:SpaceModel=>WithLp.ofLp t) eq)
  let F:H.outside→Z:=fun x=>⟨π (C.toFun x.val),good x⟩
  have same (x y:H.outside) (h:(orbitSetoid H.flow H.outside).r x y):F x=F y:=by
    obtain ⟨t,e⟩:=h
    apply Subtype.ext
    change π (C.toFun x.val)=π (C.toFun y.val)
    rw [←e,flow t x.val x.property,map_add,map_smul,(mp_actual_one_pole_spatial_projection_slots 0).1,smul_zero,add_zero]
  let f:=Quotient.lift F same
  have inside (w:Z):L w.val∈MPregion P:=(P.mp_actual_native_spatial_insertion_in_true_region_iff w.val).2 w.property
  let sec:Z→(MPregion P):=fun w=>⟨L w.val,inside w⟩
  let I:Z→H.outside:=fun w=>⟨C.invFun (sec w),C.mapsInv (inside w)⟩
  let g:=fun w:Z=>Q (I w)
  have left (q:OrbitSpace H.flow H.outside):g (f q)=q:=by
    refine Quotient.inductionOn q (fun x=>?_ )
    change Q (I (F x))=Q x
    apply Quotient.sound
    let z:=C.toFun x.val
    let t:=α*(z 0)
    let w:=I (F x)
    refine ⟨t,?_⟩
    have origin:C.toFun w.val=L (F x).val:=C.right_inv (inside (F x))
    have tm:t/α=z 0:=by dsimp [t];field_simp
    have eq:C.toFun (H.flow.eval t w.val)=z:=by
      rw [flow t w.val w.property,origin,tm,add_comm]
      exact mp_actual_native_clock_plus_spatial_projection_is_the_same_vector z
    exact (C.left_inv (H.outside_stationary t w.property)).symm.trans ((congrArg C.invFun eq).trans (C.left_inv x.property))
  have right (w:Z):f (g w)=w:=by
    apply Subtype.ext
    change π (C.toFun (C.invFun (L w.val)))=w.val
    rw [C.right_inv (inside w)]
    exact mp_actual_angular_spatial_coordinate_projection_is_original w.val
  have cs:Continuous (fun x:H.outside=>C.toFun x.val):=continuousOn_iff_continuous_domRestrict.mp C.smooth.continuousOn
  have ci:Continuous (fun z:(MPregion P)=>C.invFun z.val):=continuousOn_iff_continuous_domRestrict.mp C.inv_smooth.continuousOn
  have fc:Continuous F:=(π.continuous.comp cs).subtype_mk _
  have sc:Continuous sec:=(L.continuous.comp continuous_subtype_val).subtype_mk _
  have ic:Continuous I:=(ci.comp sc).subtype_mk _
  have cq:Continuous Q:=continuous_coinduced_rng
  have qf:Continuous f:=by
    rw [continuous_def] at fc ⊢
    intro U u
    change IsOpen (Q ⁻¹' (f ⁻¹' U))
    exact fc U u
  exact ⟨⟨⟨f,g,left,right⟩,qf,cq.comp ic⟩,fun _=>rfl⟩
end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_native_clock_plus_spatial_projection_is_the_same_vector
#print axioms EMClassification.MPCenters.mp_actual_affine_stationary_chart_identifies_every_true_orbit_with_the_marked_spatial_point
