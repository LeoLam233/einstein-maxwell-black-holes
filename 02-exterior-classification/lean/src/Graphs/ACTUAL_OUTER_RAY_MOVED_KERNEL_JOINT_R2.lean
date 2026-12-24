import TOD4_GRAPH_ACTUAL_OUTER_RAY_TIME_CUT_INTEGRAL_R2
import Mathlib.MeasureTheory.Measure.Prod

/-! The actual centers of the radial integrals depend jointly
measurably on the space and time variables. The same nonlinear
height comparison uses the true affine image at each positive t,
and that image lies in the quadratic-kernel time wedge. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

def actualOuterHeightRayInverse (x : SpaceModel) (t : ℝ) (z : SpaceModel) : SpaceModel :=
  x+t⁻¹ • (z-x)

theorem actualOuterHeight_original_ray_mobile_image_iff_same_inverse
    (U : Set SpaceModel) (x z : SpaceModel) (t : ℝ) (T : 0<t) :
    z∈actualOuterHeightRayMap x t '' U ↔ actualOuterHeightRayInverse x t z∈U := by
  have I (y : SpaceModel) : actualOuterHeightRayInverse x t (actualOuterHeightRayMap x t y)=y := by
    unfold actualOuterHeightRayInverse actualOuterHeightRayMap
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ T.ne',one_smul]
    abel
  have R : actualOuterHeightRayMap x t (actualOuterHeightRayInverse x t z)=z := by
    unfold actualOuterHeightRayInverse actualOuterHeightRayMap
    rw [add_sub_cancel_left,smul_smul,mul_inv_cancel₀ T.ne',one_smul]
    abel
  constructor
  · rintro ⟨y,Y,rfl⟩
    rw [I]
    exact Y
  · intro Z
    exact ⟨_,Z,R⟩

theorem actualOuterHeight_original_ray_inverse_joint_measurable (x : SpaceModel) :
    Measurable (fun p : SpaceModel×ℝ=>actualOuterHeightRayInverse x p.2 p.1) := by
  unfold actualOuterHeightRayInverse
  exact measurable_const.add (measurable_snd.inv.smul (measurable_fst.sub measurable_const))

theorem actualOuterHeight_original_ray_fixed_t_image_is_measurable
    (U : Set SpaceModel) (M : MeasurableSet U) (x : SpaceModel) (t : ℝ) (T : 0<t) :
    MeasurableSet (actualOuterHeightRayMap x t '' U) := by
  have E : actualOuterHeightRayMap x t '' U=(actualOuterHeightRayInverse x t)⁻¹' U :=
    Set.ext (fun z=>actualOuterHeight_original_ray_mobile_image_iff_same_inverse U x z t T)
  rw [E]
  exact ((actualOuterHeight_original_ray_inverse_joint_measurable x).comp
    (measurable_id.prodMk measurable_const)) M

def actualOuterHeightRayMovedKernel
    (U : Set SpaceModel) (x : SpaceModel) (g : SpaceModel→ℝ) (p : SpaceModel×ℝ) : ℝ :=
  ({q : SpaceModel×ℝ | actualOuterHeightRayInverse x q.2 q.1∈U}).indicator
    (fun q=>‖q.1-x‖/(q.2^4)*g q.1) p

theorem actualOuterHeight_moved_ray_actual_kernel_joint_measurable
    (U : Set SpaceModel) (Um : MeasurableSet U) (x : SpaceModel)
    (g : SpaceModel→ℝ) (G : Measurable g) :
    Measurable (actualOuterHeightRayMovedKernel U x g) := by
  unfold actualOuterHeightRayMovedKernel
  apply (((measurable_fst.sub measurable_const).norm.div (measurable_snd.pow_const (4:ℕ))).mul
    (G.comp measurable_fst)).indicator
  exact (actualOuterHeight_original_ray_inverse_joint_measurable x) Um

theorem actualOuterHeight_moved_ray_same_true_kernel_below_time_wedge
    (U : Set SpaceModel) (x : SpaceModel) (L : ℝ) (size : ∀ y∈U,‖y-x‖≤L)
    (g : SpaceModel→ℝ) (G : ∀ z,0≤g z)
    (z : SpaceModel) (t : ℝ) (T : 0<t) :
    0≤actualOuterHeightRayMovedKernel U x g (z,t) ∧
      actualOuterHeightRayMovedKernel U x g (z,t)≤
        actualOuterHeightRayTimeWedge L ‖z-x‖ t*g z := by
  unfold actualOuterHeightRayMovedKernel actualOuterHeightRayTimeWedge
  by_cases Z : actualOuterHeightRayInverse x t z∈U
  · obtain ⟨y,Y,E⟩ :=
      (actualOuterHeight_original_ray_mobile_image_iff_same_inverse U x z t T).mpr Z
    have A : ‖z-x‖≤L*t := by
      rw [←E,actualOuterHeightRayMap,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos T,mul_comm L]
      exact mul_le_mul_of_nonneg_left (size y Y) T.le
    rw [indicator_of_mem (show (z,t)∈{q : SpaceModel×ℝ | actualOuterHeightRayInverse x q.2 q.1∈U} from Z),
      indicator_of_mem (show t∈{s : ℝ | ‖z-x‖≤L*s} from A)]
    exact ⟨mul_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg T.le _)) (G z),le_rfl⟩
  · rw [indicator_of_notMem (show (z,t)∉{q : SpaceModel×ℝ | actualOuterHeightRayInverse x q.2 q.1∈U} from Z)]
    refine ⟨le_rfl,mul_nonneg ?_ (G z)⟩
    by_cases K : ‖z-x‖≤L*t
    · rw [indicator_of_mem (show t∈{s : ℝ | ‖z-x‖≤L*s} from K)]
      exact div_nonneg (norm_nonneg _) (pow_nonneg T.le _)
    · rw [indicator_of_notMem (show t∉{s : ℝ | ‖z-x‖≤L*s} from K)]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuterHeight_original_ray_mobile_image_iff_same_inverse
#print axioms EMClassification.Tod4.actualOuterHeight_original_ray_inverse_joint_measurable
#print axioms EMClassification.Tod4.actualOuterHeight_original_ray_fixed_t_image_is_measurable
#print axioms EMClassification.Tod4.actualOuterHeight_moved_ray_actual_kernel_joint_measurable
#print axioms EMClassification.Tod4.actualOuterHeight_moved_ray_same_true_kernel_below_time_wedge
