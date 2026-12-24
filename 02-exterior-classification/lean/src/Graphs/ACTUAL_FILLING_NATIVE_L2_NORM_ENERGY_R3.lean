import TOD4_GRAPH_WEAK_COMPLETION_R2

/-! The norm in the true closed graph is exactly the original
integrated scalar plus gradient energy, including the actual
a.e. representatives from the native smooth core. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology BigOperators ENNReal
noncomputable section
variable {B G : Type*} [MeasurableSpace B]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem actualFilling_native_L2_norm_is_same_physical_energy
    (μ : Measure B) (w : StationaryGraphHilbertPair (Lp ℝ 2 μ) (Lp G 2 μ))
    (u : B→ℝ) (W : B→G)
    (hu : ((stationaryGraphScalarRead w : Lp ℝ 2 μ) : B→ℝ)=ᵐ[μ] u)
    (hW : ((stationaryGraphGradientRead w : Lp G 2 μ) : B→G)=ᵐ[μ] W) :
    ‖w‖^2=(∫ x,(u x)^2 ∂μ)+∫ x,‖W x‖^2 ∂μ := by
  let f : Lp ℝ 2 μ := stationaryGraphScalarRead w
  let g : Lp G 2 μ := stationaryGraphGradientRead w
  have h : ‖w‖^2=‖f‖^2+‖g‖^2 := WithLp.prod_norm_sq_eq_of_L2 w
  rw [h,←real_inner_self_eq_norm_sq f,←real_inner_self_eq_norm_sq g,L2.inner_def,L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [hu] with x hx
    change inner ℝ (f x) (f x)=(u x)^2
    rw [hx,Real.inner_apply,pow_two]
  · apply integral_congr_ae
    filter_upwards [hW] with x hx
    rw [hx,real_inner_self_eq_norm_sq]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_L2_norm_is_same_physical_energy