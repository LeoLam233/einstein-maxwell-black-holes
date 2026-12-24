import TOD6_OTHER_END_ACTUAL_ON_ANY_ALREADY_CHOSEN_ORIGINAL_ORDINARY_ANGLE_CHART_OVERLAPPING_THE_GENUINE_SMOOTH_CORNER_FLOW_A_UNIQUE_GERM_OF_TRANSVERSE_READINGS_IS_COMPUTED_WITH_THE_ACTUAL_NULL_CLOCK_HELD_FIXED_R3
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem a_true_corner_to_ordinary_generator_angle_change_that_preserves_the_actual_positive_screen_metric_owns_a_smooth_local_inverse_in_equal_dimensions_without_constructing_any_reverse_angular_clock
    {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (P:E→V) (x:E) (smooth:ContDiffAt ℝ ∞ P x) (dim:Module.finrank ℝ E=Module.finrank ℝ V)
    (G:E→L[ℝ]E→L[ℝ]ℝ) (K:V→L[ℝ]V→L[ℝ]ℝ)
    (pos:∀w:E,w≠0→0<G w w) (iso:∀w:E,K (fderiv ℝ P x w) (fderiv ℝ P x w)=G w w):
    ∃I:OpenPartialHomeomorph E V,x∈I.source ∧ P x∈I.target ∧
      (∀y:E,I y=P y) ∧ I.symm (P x)=x ∧ ContDiffAt ℝ ∞ I.symm (P x) ∧
      (∀ᶠ y in 𝓝 x,I.symm (P y)=y) ∧ ∀ᶠ z in 𝓝 (P x),P (I.symm z)=z:=by
  let L:=fderiv ℝ P x
  have inj:Function.Injective L:=by
    intro v w eq
    by_contra ne
    have h:v-w≠0:=sub_ne_zero.mpr ne
    have e:L (v-w)=0:=by rw [map_sub,eq,sub_self]
    have k:=iso (v-w)
    change K (L (v-w)) (L (v-w))=G (v-w) (v-w) at k
    rw [e,map_zero] at k
    exact (pos _ h).ne k
  have sur:Function.Surjective L:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) dim).mp inj
  let U:E≃L[ℝ]V:=(LinearEquiv.ofBijective L.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have eq:(U:E→L[ℝ]V)=L:=ContinuousLinearMap.ext (fun _=>rfl)
  have D:HasFDerivAt P (U:E→L[ℝ]V) x:=eq.symm ▸ (smooth.differentiableAt (by simp)).hasFDerivAt
  let I:=smooth.toOpenPartialHomeomorph P D (by simp)
  have xi:x∈I.source:=smooth.mem_toOpenPartialHomeomorph_source D (by simp)
  have ti:P x∈I.target:=smooth.image_mem_toOpenPartialHomeomorph_target D (by simp)
  have inv:ContDiffAt ℝ ∞ I.symm (P x):=smooth.to_localInverse D (by simp)
  have p(y:E):I y=P y:=rfl
  refine ⟨I,xi,ti,p,I.left_inv xi,inv,?_,?_⟩
  · filter_upwards [I.open_source.mem_nhds xi] with y hy;exact I.left_inv hy
  · filter_upwards [I.open_target.mem_nhds ti] with y hy;exact I.right_inv hy
end
end EMClassification
#print axioms EMClassification.a_true_corner_to_ordinary_generator_angle_change_that_preserves_the_actual_positive_screen_metric_owns_a_smooth_local_inverse_in_equal_dimensions_without_constructing_any_reverse_angular_clock
