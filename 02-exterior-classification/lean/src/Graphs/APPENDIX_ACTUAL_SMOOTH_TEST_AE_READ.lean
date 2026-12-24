import integration_tod3.SpinActualMollificationL1
import TOD6_HORIZON_UNIT_KERNEL_R2

/-! A real locally integrated density which vanishes against the
actual smooth compact tests vanishes a.e. in the same chart.
Use the same shrinking real kernels, available locally once
their radius is below the chart margin. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section

def actualGraphShrinkingKernel (n : ℕ) : ContDiffBump (0:SpaceModel) where
  rIn := (1/((n:ℝ)+1))/2
  rOut := 1/((n:ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

theorem actualGraph_shrinking_kernel_limits :
    Tendsto (fun n=>(actualGraphShrinkingKernel n).rOut) atTop (𝓝 0) ∧
      ∀ n,(actualGraphShrinkingKernel n).rOut≤2*(actualGraphShrinkingKernel n).rIn := by
  constructor
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n
    change 1/((n:ℝ)+1)≤2*((1/((n:ℝ)+1))/2)
    ring_nf
    exact le_rfl

theorem actualGraph_same_density_detected_by_local_tests
    (Ω : Opens SpaceModel) (f : SpaceModel→ℝ) (if' : Integrable f volume)
    (test : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ →
      (∫ x,φ x*f x)=0) :
    ∀ᵐ x ∂(volume : Measure SpaceModel).restrict Ω,f x=0 := by
  let φ := actualGraphShrinkingKernel
  have i := actualGraph_shrinking_kernel_limits
  have ae := normalized_mollification_L1_ae i.1 i.2 if'
  filter_upwards [ae_restrict_of_ae ae,ae_restrict_mem Ω.isOpen.measurableSet] with x hx hx'
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.1 (Ω.isOpen.mem_nhds hx')
  have hcut : ∀ᶠ n in atTop,(φ n).rOut<r := i.1 (Iio_mem_nhds hr)
  have zero : ∀ᶠ n in atTop,realMollification volume ((φ n).normed volume) f x=0 := by
    filter_upwards [hcut] with n hn
    let ψ := fun y=>((φ n).normed (volume : Measure SpaceModel)) (x-y)
    have k := reflected_kernel_test ((φ n).normed volume) (φ n).contDiff_normed
      (φ n).hasCompactSupport_normed x
    have supp : tsupport ψ⊆closedBall x (φ n).rOut := by
      apply closure_minimal _ isClosed_closedBall
      intro y hy
      have v := subset_tsupport ((φ n).normed volume)
        (show ((φ n).normed (volume : Measure SpaceModel)) (x-y)≠0 from hy)
      rw [(φ n).tsupport_normed_eq,mem_closedBall,dist_zero_right] at v
      rw [mem_closedBall,dist_eq_norm,norm_sub_rev]
      exact v
    rw [realMollification_read]
    exact test ψ ⟨k.1,k.2.1,supp.trans ((closedBall_subset_ball hn).trans inc)⟩
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr' (zero.mono (fun n hn=>hn.symm)))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_shrinking_kernel_limits
#print axioms EMClassification.Tod4.actualGraph_same_density_detected_by_local_tests
