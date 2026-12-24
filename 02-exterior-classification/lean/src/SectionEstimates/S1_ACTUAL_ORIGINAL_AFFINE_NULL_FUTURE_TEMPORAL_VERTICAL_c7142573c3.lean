import TOD4_TOD5_S1_ACTUAL_ORDINARY_NULL_FACE_HEIGHT_TRUE_FUTURE_CONORMAL_R2
import TOD6_HORIZON_ACTUAL_CORNER_WRITTEN_SIGNED_HEIGHT_CONORMALS_EXACT_R4

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1800000 in
/-- The true original signed null height, cooriented by the old
future timelike vertical, is strictly increasing along any
new genuine future timelike vertical at the same physical point.
Nonnegativity is strengthened by nonzero null/timelike pairing. -/
theorem ClassificationInput.actualS1_original_null_height_conormal_is_strictly_positive_on_every_true_future_vertical
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (A : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel) (h : SpaceModel→ℝ)
    (x : SpaceModel) (z : SpaceTimeModel) (Z : z∈(extChartAt STModel p).target) :
    let G := coordTensor H.g p
    let V := writtenTime H.timeDirection p
    let L := originalCornerAmbientConormal A (fderiv ℝ h x)
    let k := chartGradient G L z
    ChartTimelike G V z (A (1,0)) →
    chartB G z k k=0 →
    ∀ v : SpaceTimeModel,ChartTimelike G V z v→0<L v := by
  intro G V L k W N v F
  have det : IsUnit (G z).det := isUnit_iff_ne_zero.mpr (actualWritten_lorentz_det_negative H.g H.lorentz p Z).ne
  have same (u : SpaceTimeModel) : chartB G z u k=L u := by
    rw [chartGradient_pair G L z u det,L.hasFDerivAt.fderiv]
  have one : L (A (1,0))=1 := by
    change (A.symm (A (1,0))).1-fderiv ℝ h x (A.symm (A (1,0))).2=1
    rw [A.symm_apply_apply]
    simp
  have k0 : k≠0 := by
    intro E
    have P := same (A (1,0))
    rw [E,map_zero,one] at P
    exact zero_ne_one P
  have nonneg : 0≤L v := by
    have C := H.actualS1_same_native_null_height_conormal_nonnegative_on_true_future
      p A h x z Z W N (A.symm v) (by rwa [A.apply_symm_apply])
    exact C
  let U := (extChartAt STModel p).target
  have C : ChartCone G U V := actualChartCone H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction p Subset.rfl
  have neq : L v≠0 := by
    rw [←same v,chartB_symm H.g H.lorentz p z v k]
    exact C.pair_ne_zero Z k0 N.le F.1
  exact lt_of_le_of_ne nonneg neq.symm

/-- In the actual new temporal product, both the scalar null
defining function and its first time derivative continue to be
the ones of the original physical face. -/
theorem ClassificationInput.actualS1_written_original_null_height_pulled_to_the_true_temporal_box_is_strictly_increasing
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (A : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel) (z₀ z : SpaceTimeModel)
    (Z : z∈(extChartAt STModel p).target)
    (h : SpaceModel→ℝ) (hD : DifferentiableAt ℝ h (A.symm (z-z₀)).2)
    (e : SpaceModel×ℝ→SpaceTimeModel) (q : SpaceModel×ℝ) (eD : DifferentiableAt ℝ e q)
    (E : e q=z) :
    let G := coordTensor H.g p
    let V := writtenTime H.timeDirection p
    let L := originalCornerAmbientConormal A (fderiv ℝ h (A.symm (z-z₀)).2)
    let k := chartGradient G L z
    ChartTimelike G V z (A (1,0)) →
    chartB G z k k=0 →
    ChartTimelike G V z (fderiv ℝ e q (0,1)) →
    0<fderiv ℝ (((fun w=>(A.symm (w-z₀)).1-h (A.symm (w-z₀)).2):SpaceTimeModel→ℝ)∘e) q (0,1) := by
  intro G V L k W N N'
  have D := (original_corner_written_height_inequalities_exact_ambient_conormals A z₀ z h hD).1
  have D' : HasFDerivAt (fun w=>(A.symm (w-z₀)).1-h (A.symm (w-z₀)).2) L (e q) := E.symm ▸ D
  rw [(D'.comp q eD.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  exact H.actualS1_original_null_height_conormal_is_strictly_positive_on_every_true_future_vertical
    p A h (A.symm (z-z₀)).2 z Z W N _ N'

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_null_height_conormal_is_strictly_positive_on_every_true_future_vertical
#print axioms EMClassification.ClassificationInput.actualS1_written_original_null_height_pulled_to_the_true_temporal_box_is_strictly_increasing

