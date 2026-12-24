import TOD6_OTHER_END_ACTUAL_ON_EACH_ORIGINAL_SELECTED_PHYSICAL_CORNER_THE_FUTURE_UPPER_AND_PAST_LOWER_NULL_AXES_BOTH_ENTER_THE_REAL_POSITIVE_GAP_STRICTLY_AND_ARE_TRANSVERSE_TO_THE_SAME_TRUE_CORNER_SURFACE_R2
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

theorem a_covector_positive_on_one_actual_future_null_axis_and_with_spacelike_kernel_reads_both_distinct_future_axes_with_the_same_strict_sign
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B:E→L[ℝ]E→L[ℝ]ℝ)
    (α:E→L[ℝ]ℝ) (u v:E) (sym:∀a b,B a b=B b a) (uu:B u u=0) (vv:B v v=0)
    (uv:B v u<0) (one:α u=1) (sp:∀w:E,w≠0→α w=0→0<B w w):
    0<α v ∧ α (-v)<0:=by
  let a:=α v
  let w:=v-a • u
  have im:α w=0:=by change α (v-a • u)=0;rw [map_sub,map_smul,one];simp [a]
  have nw:w≠0:=by
    intro eq
    have vq:v=a • u:=sub_eq_zero.mp eq
    have eq0:B v u=0:=by rw [vq,map_smul,smul_apply,uu,smul_zero]
    exact uv.ne eq0
  have pos:=sp w nw im
  have real:B w w= -2*a*B v u:=by
    change B (v-a • u) (v-a • u)=_
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,uu,vv,sym u v]
    ring
  have positive:0<a:=by
    by_contra hp
    have pr:0≤a*B v u:=mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hp) uv.le
    nlinarith only [pos,real,pr]
  exact ⟨positive,by rw [map_neg];exact neg_lt_zero.mpr positive⟩
end
end EMClassification
#print axioms EMClassification.a_covector_positive_on_one_actual_future_null_axis_and_with_spacelike_kernel_reads_both_distinct_future_axes_with_the_same_strict_sign
