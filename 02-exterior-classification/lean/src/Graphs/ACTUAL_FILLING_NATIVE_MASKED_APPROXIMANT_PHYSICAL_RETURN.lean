import TOD4_GRAPH_ACTUAL_FILLING_WRITE_COMPACT_PHYSICAL_CORE
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_LOCALIZED_HOLDER_EXTENSION_R3

/-! Return one true written smooth approximation to the
original compact physical manifold through its enlarged
cutoff. The physical target is exactly the old partition
term and both near and off-chart values obey the uniform limit. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

theorem actualFilling_masked_written_smooth_is_original_physical_smooth
    (e : OpenPartialHomeomorph B SpaceModel)
    (eC : ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ e e.source)
    (η : B→ℝ) (ηC : ContMDiff CutModel 𝓘(ℝ) ∞ η) (ηS : tsupport η⊆e.source)
    (f : SpaceModel→ℝ) (F : ContDiff ℝ ∞ f) :
    ContMDiff CutModel 𝓘(ℝ) ∞ (fun x=>η x*f (e x)) := by
  intro x
  by_cases hx : x∈e.source
  · have fC : ContMDiff 𝓘(ℝ,SpaceModel) 𝓘(ℝ) ∞ f := contMDiff_iff_contDiff.mpr F
    exact ηC.contMDiffAt.mul (fC.contMDiffAt.comp x (eC.contMDiffAt (e.open_source.mem_nhds hx)))
  · have z : (fun y=>η y*f (e y))=ᶠ[𝓝 x] (fun _=>0) := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.eventually_mem (fun k=>hx (ηS k))] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
    exact (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq z

omit [ChartedSpace SpaceModel B] in
theorem actualFilling_masked_chart_uniform_limit_is_original_partition_term
    (e : OpenPartialHomeomorph B SpaceModel)
    (η χ F : B→ℝ) (ηS : tsupport η⊆e.source)
    (ηB : ∀ x,η x∈Icc (0:ℝ) 1) (χS : tsupport χ⊆e.source)
    (η1 : ∀ x∈tsupport χ,η x=1)
    (g : ℕ→SpaceModel→ℝ) (G : TendstoUniformly g (actualFillingWriteCompactChart e (fun x=>χ x*F x)) atTop) :
    TendstoUniformly (fun n x=>η x*g n (e x)) (fun x=>χ x*F x) atTop := by
  classical
  let f := actualFillingWriteCompactChart e (fun x=>χ x*F x)
  have E (x : B) : χ x*F x=η x*f (e x) := by
    by_cases hx : x∈e.source
    · have fX : f (e x)=χ x*F x := by
        unfold f actualFillingWriteCompactChart
        rw [piecewise_eq_of_mem _ _ _ (e.map_source hx)]
        change χ (e.symm (e x))*F (e.symm (e x))=_
        rw [e.left_inv hx]
      rw [fX]
      by_cases y : x∈tsupport χ
      · rw [η1 x y,one_mul]
      · rw [image_eq_zero_of_notMem_tsupport y,zero_mul,mul_zero]
    · have Q : χ x=0 := image_eq_zero_of_notMem_tsupport (fun h=>hx (χS h))
      have R : η x=0 := image_eq_zero_of_notMem_tsupport (fun h=>hx (ηS h))
      rw [Q,R,zero_mul,zero_mul]
  rw [Metric.tendstoUniformly_iff]
  intro ε ε₀
  filter_upwards [Metric.tendstoUniformly_iff.mp G ε ε₀] with n hn x
  rw [Real.dist_eq,E,←mul_sub,abs_mul]
  have H : |η x|≤1 := by rw [abs_of_nonneg (ηB x).1];exact (ηB x).2
  exact (mul_le_mul_of_nonneg_right H (abs_nonneg _)).trans_lt
    (by simpa only [one_mul,Real.dist_eq,f] using hn (e x))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_masked_written_smooth_is_original_physical_smooth
#print axioms EMClassification.Tod4.actualFilling_masked_chart_uniform_limit_is_original_partition_term