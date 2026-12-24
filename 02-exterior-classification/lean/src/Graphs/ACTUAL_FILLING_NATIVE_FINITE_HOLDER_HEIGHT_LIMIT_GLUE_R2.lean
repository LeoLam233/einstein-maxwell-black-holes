import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_BOX_ATLAS_R5
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_JOINT_UNIFORM_JET_LIMIT_R2

/-! A joint limit on the actual finite bases is one physical
height, including on overlaps and the edges of the chosen
cores. The very same subsequence is uniformly convergent on
the original entire compact manifold. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric
open scoped Topology BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [Finite ι]

theorem actualFilling_finite_written_height_limits_glue_same_physical_uniform
    (A : ActualFillingHolderAtlas B ι) (u : ℕ→B→ℝ)
    (f : ℕ→∀ i,A.core i→ᵇℝ) (g : ∀ i,A.core i→ᵇℝ)
    (read : ∀ n i (x : A.core i),f n i x=u n ((A.chart i).symm x.val))
    (L : ∀ i,Tendsto (fun n=>f n i) atTop (𝓝 (g i))) :
    ∃ q : B→ℝ,TendstoUniformly u q atTop ∧
      ∀ i (y : A.core i),g i y=q ((A.chart i).symm y.val) := by
  classical
  choose i X Y using A.cover
  let v (x : B) : A.core (i x) := ⟨A.chart (i x) x,interior_subset (Y x)⟩
  let q : B→ℝ := fun x=>g (i x) (v x)
  have val (x : B) (n : ℕ) : f n (i x) (v x)=u n x := by
    rw [read]
    change u n ((A.chart (i x)).symm (A.chart (i x) x))=_
    rw [(A.chart (i x)).left_inv (X x)]
  have haveL (x : B) : Tendsto (fun n=>u n x) atTop (𝓝 (q x)) := by
    have H := ((BoundedContinuousFunction.lipschitz_eval_const (v x)).continuous.tendsto
      (g (i x))).comp (L (i x))
    change Tendsto (fun n=>f n (i x) (v x)) atTop (𝓝 (q x)) at H
    simpa only [val] using H
  refine ⟨q,?_,?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε ε₀
    have eqn (j : ι) : ∀ᶠ n in atTop,‖f n j-g j‖<ε :=
      (tendsto_iff_norm_sub_tendsto_zero.mp (L j)).eventually (Iio_mem_nhds ε₀)
    filter_upwards [Filter.eventually_all.mpr eqn] with n hn x
    rw [Real.dist_eq,abs_sub_comm,←val x n]
    change |f n (i x) (v x)-g (i x) (v x)|<ε
    have b : |f n (i x) (v x)-g (i x) (v x)|≤‖f n (i x)-g (i x)‖ := by
      simpa only [BoundedContinuousFunction.sub_apply,Real.norm_eq_abs] using
        (f n (i x)-g (i x)).norm_coe_le_norm (v x)
    exact b.trans_lt (hn (i x))
  · intro j y
    have Lz := ((BoundedContinuousFunction.lipschitz_eval_const y).continuous.tendsto (g j)).comp (L j)
    change Tendsto (fun n=>f n j y) atTop (𝓝 (g j y)) at Lz
    have R := haveL ((A.chart j).symm y.val)
    rw [show (fun n=>f n j y)=fun n=>u n ((A.chart j).symm y.val) from funext (fun n=>read n j y)] at Lz
    exact tendsto_nhds_unique Lz R

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_finite_written_height_limits_glue_same_physical_uniform