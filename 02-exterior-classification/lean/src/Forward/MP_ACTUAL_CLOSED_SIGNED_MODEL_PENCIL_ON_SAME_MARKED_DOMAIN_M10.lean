import TOD2_FORWARD_MP_ACTUAL_SIGNED_PENCIL_SMOOTH_ON_EXACT_PUNCTURED_EXTERIOR_M10
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_FULL_MAXWELL_R13

/-! Both real Maxwell equations from the true MP geometry make
every identified constant charge pencil closed on precisely the
labeled punctured domain, using the actual matrix exterior derivative. -/
namespace EMClassification.MPCenters
open Set Function Filter Topology Tod4 ConverseGlue
open scoped BigOperators ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_marked_signed_pencil_closed_on_the_true_complement
    (P:MPCenters k) (a b:ℝ) (z:E) (Z:actualSingleCoulombSpatialProjection z∉range P.mpActualEuclideanCenter)
    (i j l:Ix4) : exteriorDerivative (P.actualMPMarkedPencil a b) z i j l=0 := by
  let U:=P.actualMPExteriorOpen
  have e:actualSingleCoulombSpatialProjection ⁻¹' (range P.mpActualEuclideanCenter)ᶜ=(U:Set E):=
    P.mp_actual_original_coulomb_projection_is_the_same_labeled_region
  have Zu:z∈U:=by
    change z∈(U:Set E)
    rw [←e]
    exact Z
  let x:P.Exterior:=⟨normMPNativeSpatialProjection z,P.actual_mp_exterior_in_original_spatial_model ⟨z,Zu⟩⟩
  let G:=P.actualMPFullNativeMetric
  let F:=P.actualMPFullNativeFaraday
  let S:Cov2:=fun w=>physicalPointDual (G w) (F w) 1
  have eq:S=hodgeTwo G F:=by
    funext w
    ext c d
    exact (physicalPointDual_eq_coord G F w 1 c d).trans (one_mul _)
  obtain ⟨fs,ss⟩:=P.mp_actual_both_unrotated_native_fields_Cinfty_in_the_labeled_exterior
  have f:exteriorDerivative F z i j l=0:=P.actualMP_native_dF_zero z x rfl i j l
  have s:exteriorDerivative S z i j l=0:=by
    rw [eq];exact P.actualMP_native_dStarF_zero z x rfl i j l
  have pd (c d n:Ix4):chartPartial (fun y=>P.actualMPMarkedPencil a b y c d) z n=
      a*chartPartial (fun y=>F y c d) z n+b*chartPartial (fun y=>S y c d) z n:=by
    have dF:DifferentiableAt ℝ (fun y=>F y c d) z:=
      ((fs c d).contDiffAt (U.isOpen.mem_nhds Zu)).differentiableAt (by simp)
    have dS:DifferentiableAt ℝ (fun y=>S y c d) z:=
      ((ss c d).contDiffAt (U.isOpen.mem_nhds Zu)).differentiableAt (by simp)
    exact congrArg (fun h:E→L[ℝ]ℝ=>h (eAxis n))
      ((dF.hasFDerivAt.const_mul a).add (dS.hasFDerivAt.const_mul b)).fderiv
  unfold exteriorDerivative at f s ⊢
  rw [pd,pd,pd]
  linear_combination a*f+b*s

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_marked_signed_pencil_closed_on_the_true_complement
