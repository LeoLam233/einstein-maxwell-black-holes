import TOD2_FORWARD_MP_ACTUAL_ORIGINAL_END_CUT_READS_ANY_SMOOTH_ANGULAR_MAP_M11
import TOD2_FORWARD_MP_ACTUAL_ROTATED_FLUX_ON_EACH_NATIVE_MARKED_SPHERE_M12

/-! Once the angular Stokes homotopy is paid, the literal original
spacetime flux, not just the coordinate integral on a substitute
sphere, is the signed sum of pole masses. Both sides use the same
physical field and the same inverse chart C.invFun. -/
namespace EMClassification.MPCenters
open Set Filter Function Topology MeasureTheory ConverseGlue Tod3.ChartCovariance
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M] {k:ℕ}

theorem mp_actual_positive_orientation_transfers_the_literal_end_flux_to_total_pole_mass
    (P:MPCenters k) (D:Set M) (C:ChartDiffeo D (MPregion P)) (B:MetricField M)
    (a b:ℝ) (read:∀z∈MPregion P,∀u v:E,B (C.invFun z) (mfderiv STModel STModel C.invFun z u)
      (mfderiv STModel STModel C.invFun z v)=chartB (P.actualMPMarkedPencil a b) z u v)
    (ι:SpaceModel→M) (r:ℝ) (r0:0<r) (far:∀i,‖P.mpActualEuclideanCenter i‖<r)
    (f:E→E) (fs:ContDiff ℝ ∞ f) (s:ℝ) (into:∀θ φ,f (actualAngularParameters θ φ s)∈MPregion P)
    (mark:∀θ φ,ι (r • angularDirection θ φ)=C.invFun (f (actualAngularParameters θ φ s))) :
    let std:=actualSphereHomotopyWrittenMap (fun _=>0) (fun _=>r)
    let A:=P.actualMPMarkedPencil a b
    (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f A (actualAngularParameters θ φ s) 1 2)=
      (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull std A (actualAngularParameters θ φ 0) 1 2) →
    coordinateSphereFlux B ι r=(∑i,P.mass i)*b := by
  intro std A transfer
  let L:=actualSphereHomotopySpatialInclusion
  let j:SpaceModel→M:=fun x=>C.invFun (L x)
  have o:IsOpen (MPregion P):=by rw [mp_actual_published_region_is_same_native_Cartesian_exterior P];exact P.actualMPExteriorOpen.isOpen
  have sc:ContDiff ℝ ∞ std:=original_actual_angular_homotopy_is_smooth (fun _=>0) (fun _=>r) contDiff_const contDiff_const
  have st (θ φ:ℝ):std (actualAngularParameters θ φ 0)=L (r • angularDirection θ φ):=by
    simp [std,actualSphereHomotopyWrittenMap,actualAngularParameters,L]
  have i₀ (θ φ:ℝ):L (r • angularDirection θ φ)∈MPregion P:=by
    apply (P.mp_actual_native_spatial_insertion_in_true_region_iff _).2
    intro i eq
    have e:=congrArg (fun x:SpaceModel=>‖x‖) eq
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos r0,original_actual_angular_direction_is_unit,mul_one] at e
    exact (far i).ne e.symm
  have o₁ := mp_actual_original_nonconstant_clock_marking_reads_true_angular_integral (MPregion P) o
    C.invFun C.inv_smooth B A read ι r f fs s into mark
  have o₂ := mp_actual_original_nonconstant_clock_marking_reads_true_angular_integral (MPregion P) o
    C.invFun C.inv_smooth B A read j r std sc 0
    (fun θ φ=>(st θ φ).symm ▸ i₀ θ φ) (fun θ φ=>congrArg C.invFun (st θ φ).symm)
  have far' (i:Fin k):‖(0:SpaceModel)-P.mpActualEuclideanCenter i‖<r:=by simpa only [zero_sub,norm_neg] using far i
  have k' := P.mp_actual_marked_rotated_flux_reads_the_enclosed_positive_poles D C B a b read j 0 r r0
    (fun i=>(far' i).ne.symm) (by intro t p;simpa only [zero_add] using i₀ t p)
    (by intro t p;simp [j,L])
  have K:(∑i:Fin k,if ‖(0:SpaceModel)-P.mpActualEuclideanCenter i‖<r then P.mass i else 0)=(∑i:Fin k,P.mass i):=by
    apply Finset.sum_congr rfl
    intro i _
    exact ite_eq_left (far' i)
  exact o₁.trans ((congrArg (fun t:ℝ=>(4*Real.pi)⁻¹*t) transfer).trans (o₂.symm.trans (K ▸ k')))

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_positive_orientation_transfers_the_literal_end_flux_to_total_pole_mass
