import TOD4_GRAPH_APPENDIX_ACTUAL_COORDINATE_REMAINDER_R3

/-! Reconstruct the actual full Fréchet derivative of the same
graph from the three genuine directional limits and their common
local Hölder bound. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Asymptotics
open scoped Topology BigOperators
noncomputable section

def actualGraphDerivativeAssemble (V : SpaceModel→Ix3→ℝ) (x : SpaceModel) :
    SpaceModel→L[ℝ]ℝ :=
  ∑ i : Ix3,V x i • PiLp.proj 2 (fun _ : Ix3=>ℝ) i

theorem actualGraphDerivativeAssemble_reads (V : SpaceModel→Ix3→ℝ) (x d : SpaceModel) :
    actualGraphDerivativeAssemble V x d=∑ i : Ix3,d i*V x i := by
  unfold actualGraphDerivativeAssemble
  rw [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change V x i*d i=d i*V x i
  exact mul_comm _ _

theorem actualGraph_full_derivative_from_same_partial_holder
    (u : SpaceModel→ℝ) (V : SpaceModel→Ix3→ℝ) (x : SpaceModel) (R C α : ℝ)
    (hR : 0<R) (hC : 0≤C) (hα : 0<α)
    (hpart : ∀ y∈ball x R,∀ i : Ix3,
      HasDerivAt (fun s : ℝ=>u (y+s • endUnitAxis i)) (V y i) 0)
    (hmod : ∀ y∈ball x R,∀ i : Ix3,|V y i-V x i|≤C*‖y-x‖^α) :
    HasFDerivAt u (actualGraphDerivativeAssemble V x) x := by
  let g := fun y : SpaceModel=>3*C*(3*‖y-x‖)^α
  have CT : ContinuousAt (fun y : SpaceModel=>3*‖y-x‖) x :=
    (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousAt
  have CT' : Tendsto g (𝓝 x) (𝓝 0) := by
    have z := (CT.rpow_const (Or.inr hα.le)).tendsto.const_mul (3*C)
    change Tendsto g (𝓝 x) (𝓝 (3*C*(3*‖x-x‖)^α)) at z
    simpa only [g,sub_self,norm_zero,mul_zero,Real.zero_rpow hα.ne'] using z
  rw [hasFDerivAt_iff_isLittleO]
  apply isLittleO_iff.2
  intro ε hε
  have rad : ball x (R/3)∈𝓝 x := ball_mem_nhds _ (by positivity)
  filter_upwards [rad,Metric.tendsto_nhds.mp CT' ε hε] with y hy hεy
  have q : ‖y-x‖<R/3 := by simpa only [mem_ball,dist_eq_norm] using hy
  have q₁ : 3*‖y-x‖<R := by linarith only [q]
  have H := actualGraph_coordinate_tangent_remainder_price u V x (y-x) R C α
    hC hα.le q₁ hpart hmod
  rw [show x+(y-x)=y by abel,←actualGraphDerivativeAssemble_reads] at H
  have g₁ : g y≤ε := by
    rw [Real.dist_eq,sub_zero] at hεy
    exact (le_abs_self _).trans hεy.le
  change |(u y-u x)-actualGraphDerivativeAssemble V x (y-x)|≤ε*‖y-x‖
  exact H.trans ((show 3*‖y-x‖*(C*(3*‖y-x‖)^α)=g y*‖y-x‖ by dsimp [g]; ring).le.trans
    (mul_le_mul_of_nonneg_right g₁ (norm_nonneg _)))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphDerivativeAssemble_reads
#print axioms EMClassification.Tod4.actualGraph_full_derivative_from_same_partial_holder
