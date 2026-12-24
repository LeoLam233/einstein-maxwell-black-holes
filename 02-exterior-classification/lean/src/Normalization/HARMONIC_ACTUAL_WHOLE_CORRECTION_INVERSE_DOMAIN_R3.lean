import TOD2_NORM_HARMONIC_ACTUAL_WHOLE_STATIONARY_CORRECTION_MAP_R3
import TOD2_NORM_HARMONIC_ACTUAL_SAME_SHEAR_INVERSE_SMOOTH_R3

/-! The fixed-point inverse is a smooth inverse on the same physical
far end. This domain contains a whole cofinal orbit tube, uniformly
in stationary time, not just a chosen sequence of representatives. -/
namespace EMClassification
open Set Filter Metric Function
open scoped ContDiff Topology BigOperators NNReal
noncomputable section
set_option autoImplicit false

def normActualRestPhysicalFarCoordinates (R:ℝ) : Set SpaceTimeModel :=
  {z|R<‖normOriginalRestDensitySpatialCL z‖}

theorem norm_actual_rest_physical_far_open (R:ℝ) : IsOpen (normActualRestPhysicalFarCoordinates R) := by
  exact isOpen_lt continuous_const normOriginalRestDensitySpatialCL.continuous.norm

theorem norm_actual_rest_whole_displacement_smooth_on_original_far
    (u:Ix4→SpaceModel→ℝ) (R:ℝ)
    (S:∀i:Ix4,ContDiffOn ℝ ∞ (u i) {x:SpaceModel|R<‖x‖}) :
    ContDiffOn ℝ ∞ (normActualRestWholeHarmonicDisplacement u) (normActualRestPhysicalFarCoordinates R) := by
  unfold normActualRestWholeHarmonicDisplacement
  apply ContDiffOn.sum
  intro i _
  exact ((S i).comp normOriginalRestDensitySpatialCL.contDiff.contDiffOn (fun _ h=>h)).smul contDiffOn_const

theorem norm_actual_rest_whole_inverse_smooth_same_mapped_domain
    (u:Ix4→SpaceModel→ℝ) (R:ℝ)
    (S:∀i:Ix4,ContDiffOn ℝ ∞ (u i) {x:SpaceModel|R<‖x‖})
    (q:ℝ≥0) (q1:q<1) (L:LipschitzWith q (normActualRestWholeHarmonicDisplacement u)) :
    let U:=normActualRestWholeHarmonicDisplacement u
    let J:=normActualRestSpatialInverse U q q1 L
    IsOpen (J ⁻¹' (normActualRestPhysicalFarCoordinates R)) ∧
      ContDiffOn ℝ ∞ J (J ⁻¹' (normActualRestPhysicalFarCoordinates R)) := by
  intro U J
  have C : Continuous J := norm_actual_rest_spatial_inverse_all_points_continuous U q q1 L
  refine ⟨(norm_actual_rest_physical_far_open R).preimage C,?_⟩
  intro x X
  have SN := norm_actual_rest_whole_displacement_smooth_on_original_far u R S
  have X' : J x∈normActualRestPhysicalFarCoordinates R := X
  have A : ContDiffAt ℝ ∞ U (J x) := (SN (J x) X').contDiffAt ((norm_actual_rest_physical_far_open R).mem_nhds X')
  have B : ‖fderiv ℝ U (J x)‖≤(q:ℝ) := norm_fderiv_le_of_lipschitz ℝ L
  have T := norm_actual_rest_actual_inverse_smooth_at_same_target U q q1 L (J x) A B
  rw [(norm_actual_rest_spatial_inverse_two_exact_identities U q q1 L).1 x] at T
  exact T.contDiffWithinAt

theorem norm_actual_rest_whole_inverse_covers_same_spatial_tail
    (u:Ix4→SpaceModel→ℝ) (U0:∀i,u i 0=0) (R:ℝ)
    (q:ℝ≥0) (q1:q<1) (L:LipschitzWith q (normActualRestWholeHarmonicDisplacement u))
    (p:ℝ≥0) (p1:p<1) (M:LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement u))
    (x:SpaceTimeModel) (X:(1+(p:ℝ))*R<‖normOriginalRestDensitySpatialCL x‖) :
    normActualRestSpatialInverse (normActualRestWholeHarmonicDisplacement u) q q1 L x ∈
      normActualRestPhysicalFarCoordinates R := by
  let P:=normOriginalRestDensitySpatialCL
  let W:=normActualRestWholeHarmonicDisplacement u
  let V:=normOriginalRestHarmonicSpatialDisplacement u
  let j:=normActualRestSpatialInverse V p p1 M
  let y:=normActualRestSpatialInverse W q q1 L x
  have F : normActualRestWholeHarmonicCoordinates u y=x :=
    (norm_actual_rest_spatial_inverse_two_exact_identities W q q1 L).1 x
  have P0 : V 0=0 := by simp [V,normOriginalRestHarmonicSpatialDisplacement,U0]
  have I : P y+V (P y)=P x := by
    rw [←norm_actual_rest_whole_harmonic_same_spatial_shear u y,F]
  have Y : j (P x)=P y := by
    rw [←I]
    exact (norm_actual_rest_spatial_inverse_two_exact_identities V p p1 M).2 (P y)
  change R<‖P y‖
  rw [←Y]
  exact norm_actual_original_rest_same_shear_exterior_covers_far V p p1 M P0 R (P x) X

theorem norm_actual_rest_whole_inverse_translates_same_time
    (u:Ix4→SpaceModel→ℝ)
    (q:ℝ≥0) (q1:q<1) (L:LipschitzWith q (normActualRestWholeHarmonicDisplacement u))
    (x:SpaceTimeModel) (t:ℝ) :
    let J:=normActualRestSpatialInverse (normActualRestWholeHarmonicDisplacement u) q q1 L
    J (x+t • eAxis 0)=J x+t • eAxis 0 := by
  intro J
  let F:=normActualRestWholeHarmonicCoordinates u
  have A (z:SpaceTimeModel) : F (J z)=z :=
    (norm_actual_rest_spatial_inverse_two_exact_identities _ q q1 L).1 z
  have B (z:SpaceTimeModel) : J (F z)=z :=
    (norm_actual_rest_spatial_inverse_two_exact_identities _ q q1 L).2 z
  have D : F (J x+t • eAxis 0)=x+t • eAxis 0 :=
    (norm_actual_rest_whole_harmonic_coordinates_commute_time u (J x) t).trans
      (congrArg (fun a:SpaceTimeModel=>a+t • eAxis 0) (A x))
  rw [←D,B]

end
end EMClassification
#print axioms EMClassification.norm_actual_rest_whole_displacement_smooth_on_original_far
#print axioms EMClassification.norm_actual_rest_whole_inverse_smooth_same_mapped_domain
#print axioms EMClassification.norm_actual_rest_whole_inverse_covers_same_spatial_tail
#print axioms EMClassification.norm_actual_rest_whole_inverse_translates_same_time

