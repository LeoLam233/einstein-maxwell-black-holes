import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WEAK_INVERSE_R10
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_L2_NORM_ENERGY_R3

/-! The weak inverse pays the actual physical L² term of its
same smooth representative. Neither a chart-renormalized
volume nor a second solution is used in the height absorption. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory ContinuousLinearMap
open scoped Topology
noncomputable section
variable {B F : Type*} [MeasurableSpace B] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem actualFilling_native_same_physical_L2_norm_price
    (μ : Measure B)
    (D : Submodule ℝ (StationaryGraphHilbertPair (Lp ℝ 2 μ) (Lp F 2 μ)))
    (R : Lp ℝ 2 μ→L[ℝ] StationaryGraphCompleted D)
    (f : Lp ℝ 2 μ) (u : B→ℝ)
    (same : u=ᵐ[μ] (stationaryGraphCompleteScalar D (R f) : B→ℝ)) :
    Integrable (fun x=>(u x)^2) μ ∧
      (∫ x,(u x)^2 ∂μ) ≤ (‖R‖*‖f‖)^2 := by
  let Q := R f
  let s := stationaryGraphCompleteScalar D Q
  have E : (fun x=>inner ℝ (s x) (s x))=ᵐ[μ] (fun x=>(u x)^2) := same.symm.mono
    (fun x hx=>by
      change s x=u x at hx
      change inner ℝ (s x) (s x)=(u x)^2
      rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs])
  have sq : (∫ x,(u x)^2 ∂μ)=‖s‖^2 := by
    rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    exact integral_congr_ae E.symm
  have n := stationaryGraph_complete_norm D Q
  have p : ‖s‖^2≤‖Q‖^2 := by
    change ‖Q‖^2=‖s‖^2+_ at n
    nlinarith only [n,sq_nonneg ‖stationaryGraphCompleteGradient D Q‖]
  refine ⟨(MeasureTheory.L2.integrable_inner s s).congr E,?_⟩
  rw [sq]
  exact p.trans (pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm f) 2)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_same_physical_L2_norm_price