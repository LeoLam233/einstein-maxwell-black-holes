import TOD2_FORWARD_MP_ACTUAL_CANONICAL_DUAL_ROTATES_SIGNED_CARTESIAN_PENCIL_M9
import TOD2_REALIZATION_MP_ACTUAL_OPEN_MANIFOLD_SMOOTH_SIGNATURE_R8
import TOD2_REALIZATION_MP_ACTUAL_SMOOTH_LOCAL_REPRESENTATIVE_OF_ONE_POLE_R6
import TOD2_REALIZATION_MP_ACTUAL_EUCLIDEAN_HARMONIC_FAR_JETS_R5
import TOD4_FIXED_CHART_STATIONARY_HODGE_R2

/-! Every signed pencil is regular and alternating on the exact open
set needed for the genuine (possibly clock-varying) end homotopy.
The punctures are the actual original labeled MP centers. -/
namespace EMClassification.MPCenters
open Set Function Filter Topology Tod4 ConverseGlue
open scoped BigOperators ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_original_coulomb_projection_is_the_same_labeled_region (P:MPCenters k) :
    actualSingleCoulombSpatialProjection ⁻¹' (range P.mpActualEuclideanCenter)ᶜ=(P.actualMPExteriorOpen:Set E) := by
  ext z
  constructor
  · intro A B
    obtain ⟨i,I⟩:=B
    exact A ⟨i,congrArg (fun x:Spatial=>WithLp.toLp 2 x) I⟩
  · intro A B
    obtain ⟨i,I⟩:=B
    exact A ⟨i,congrArg (fun x:SpaceModel=>WithLp.ofLp x) I⟩

theorem mp_actual_both_unrotated_native_fields_Cinfty_in_the_labeled_exterior
    (P:MPCenters k) :
    let U: Set E:=P.actualMPExteriorOpen
    let G:=P.actualMPFullNativeMetric
    let F:=P.actualMPFullNativeFaraday
    let S:Cov2:=fun w=>physicalPointDual (G w) (F w) 1
    (∀i j,ContDiffOn ℝ ∞ (fun w=>F w i j) U)∧
    (∀i j,ContDiffOn ℝ ∞ (fun w=>S w i j) U) := by
  intro U G F S
  have g (i j:Ix4):ContDiffOn ℝ ∞ (fun w=>G w i j) U:=fun w W=>
    ((P.actual_mp_manifold_exterior_native_coefficients_smooth ⟨w,W⟩).1 i j).contDiffWithinAt
  have f (i j:Ix4):ContDiffOn ℝ ∞ (fun w=>F w i j) U:=fun w W=>
    ((P.actual_mp_manifold_exterior_native_coefficients_smooth ⟨w,W⟩).2 i j).contDiffWithinAt
  have den (w:E) (_W:w∈U):(G w).det<0:=by
    let h:=P.actualMPFullNativeH w
    have pos:0<h:=P.actualMPAmbientH_pos _
    have d:(mpStaticNativeMetric h).det= -(h^2)^2:=by
      simp [mpStaticNativeMetric,Matrix.det_diagonal,Fin.prod_univ_succ]
      field_simp [pos.ne']
    change (mpStaticNativeMetric h).det<0
    rw [d]
    exact neg_lt_zero.mpr (sq_pos_of_pos (sq_pos_of_pos pos))
  refine ⟨f,?_⟩
  intro i j
  have eq:(fun w:E=>S w i j)=(fun w=>∑a:Ix4,∑b:Ix4,normActualHodgeCoefficient (G w) i j a b*F w a b):=
    funext fun w=>norm_actual_hodge_same_input_two_form_linear_coefficients (G w) (F w) i j
  rw [eq]
  refine norm_actual_contDiffOn_finite_sum U Finset.univ _ ?_
  intro a _
  exact norm_actual_contDiffOn_finite_sum U Finset.univ _ (fun b _=>
    (norm_actual_hodge_coefficient_smooth_on_negative_determinant U G g den i j a b).mul (f a b))

theorem mp_actual_marked_pencil_regular_and_skew_on_its_punctured_open
    (P:MPCenters k) (a b:ℝ) :
    let Z: Set E:=actualSingleCoulombSpatialProjection ⁻¹' (range P.mpActualEuclideanCenter)ᶜ
    (∀i j,ContDiffOn ℝ ∞ (fun w=>P.actualMPMarkedPencil a b w i j) Z)∧
    (∀w:E,(P.actualMPMarkedPencil a b w).transpose = -P.actualMPMarkedPencil a b w) := by
  intro Z
  have u:Z=(P.actualMPExteriorOpen:Set E):=P.mp_actual_original_coulomb_projection_is_the_same_labeled_region
  let G:=P.actualMPFullNativeMetric
  let F:=P.actualMPFullNativeFaraday
  let S:Cov2:=fun w=>physicalPointDual (G w) (F w) 1
  obtain ⟨Fs,Ss⟩:=P.mp_actual_both_unrotated_native_fields_Cinfty_in_the_labeled_exterior
  refine ⟨?_,?_⟩
  · intro i j
    rw [u]
    exact (contDiffOn_const.mul (Fs i j)).add (contDiffOn_const.mul (Ss i j))
  · intro w
    have ff (i j:Ix4):F w i j= -F w j i:=by
      change mpStaticLogElectricFaraday _ _ i j= -mpStaticLogElectricFaraday _ _ j i
      refine Fin.cases ?_ (fun t=>?_) i <;> refine Fin.cases ?_ (fun s=>?_) j
      · change (0:ℝ) = -0; exact neg_zero.symm
      · change _⁻¹*_ = -(-_⁻¹*_); ring
      · change -_⁻¹*_ = -(_⁻¹*_); ring
      · change (0:ℝ) = -0; exact neg_zero.symm
    have sg (i j:Ix4):S w i j= -S w j i:=by
      change physicalPointDual (G w) (F w) 1 i j= -physicalPointDual (G w) (F w) 1 j i
      rw [←writtenFixedHodge_eq_physical]
      exact writtenFixedHodge_skew G F 1 w i j
    ext i j
    change a*F w j i+b*S w j i= -(a*F w i j+b*S w i j)
    rw [ff j i,sg j i]
    ring

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_coulomb_projection_is_the_same_labeled_region
#print axioms EMClassification.MPCenters.mp_actual_both_unrotated_native_fields_Cinfty_in_the_labeled_exterior
#print axioms EMClassification.MPCenters.mp_actual_marked_pencil_regular_and_skew_on_its_punctured_open
