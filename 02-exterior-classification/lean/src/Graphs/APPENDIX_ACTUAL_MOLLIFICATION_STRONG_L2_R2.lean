import TOD4_GRAPH_APPENDIX_ACTUAL_MOLLIFIER_JENSEN_R2
/-! Strong L² convergence for the true normalized mollification
of an integrable weak derivative. The moving positive bound is
reduced to a fixed dominated term and a strong L¹ square term. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section

theorem actualGraph_normalized_mollification_strong_L2
    (φ : ℕ→ContDiffBump (0:SpaceModel)) (K : ℝ)
    (R : Tendsto (fun n=>(φ n).rOut) atTop (𝓝 0)) (buf : ∀ n,(φ n).rOut≤K*(φ n).rIn)
    (u : SpaceModel→ℝ) (iu : Integrable u volume) (ju : Integrable (fun x=>u x^2) volume) :
    let U := fun n=>realMollification volume ((φ n).normed volume) u
    (∀ n,Integrable (fun x=>(U n x-u x)^2) volume) ∧
      Tendsto (fun n=>∫ x,(U n x-u x)^2) atTop (𝓝 0) := by
  intro U
  let V := fun n=>realMollification volume ((φ n).normed volume) (fun x=>u x^2)
  let P := fun x=>4*u x^2
  let B := fun n x=>2*|V n x-u x^2|
  let E := fun n x=>(U n x-u x)^2
  let A := fun n x=>min (E n x) (P x)
  let μ := (volume : Measure SpaceModel)
  have iV (n : ℕ) : Integrable (V n) μ := normalized_mollification_integrable (φ n) ju
  have iU (n : ℕ) : Integrable (U n) μ := normalized_mollification_integrable (φ n) iu
  have iP : Integrable P μ := ju.const_mul _
  have iB (n : ℕ) : Integrable (B n) μ := ((iV n).sub ju).abs.const_mul _
  have mE (n : ℕ) : AEStronglyMeasurable (E n) μ :=
    ((iU n).aestronglyMeasurable.sub iu.aestronglyMeasurable).pow 2
  have mA (n : ℕ) : AEStronglyMeasurable (A n) μ :=
    ((mE n).aemeasurable.min iP.aemeasurable).aestronglyMeasurable
  have pp (x : SpaceModel) : 0≤P x := mul_nonneg (by norm_num) (sq_nonneg _)
  have ap (n : ℕ) (x : SpaceModel) : 0≤A n x := le_min (sq_nonneg _) (pp x)
  have cap (n : ℕ) (x : SpaceModel) : E n x≤P x+B n x := by
    have hj := actualGraph_mollification_Jensen_square (φ n) u iu ju x
    have Q : (U n x-u x)^2≤2*(U n x)^2+2*(u x)^2 := by nlinarith only [sq_nonneg (U n x+u x)]
    have H := le_abs_self (V n x-u x^2)
    change (U n x)^2≤V n x at hj
    dsimp only [E,P,B]
    linarith only [Q,hj,H]
  have price (n : ℕ) (x : SpaceModel) : E n x≤A n x+B n x := by
    by_cases q : E n x≤P x
    · change E n x≤min (E n x) (P x)+B n x
      rw [min_eq_left q]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (abs_nonneg _))
    · change E n x≤min (E n x) (P x)+B n x
      rw [min_eq_right (le_of_not_ge q)]
      exact cap n x
  have aBd (n : ℕ) : ∀ᵐ x ∂μ,‖A n x‖≤P x := ae_of_all _ (fun x=>by
    rw [Real.norm_of_nonneg (ap n x)]
    exact min_le_right _ _)
  have iA (n : ℕ) : Integrable (A n) μ := iP.mono' (mA n) (aBd n)
  have iE (n : ℕ) : Integrable (E n) μ := ((iA n).add (iB n)).mono' (mE n)
    (ae_of_all _ (fun x=>by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact price n x))
  have U₀ := normalized_mollification_L1_ae R buf iu
  have Y : ∀ᵐ x ∂μ,Tendsto (fun n=>A n x) atTop (𝓝 0) := by
    filter_upwards [U₀] with x hx
    have C : Tendsto (fun _ : ℕ=>u x) atTop (𝓝 (u x)) := tendsto_const_nhds
    have B₀ : Tendsto (fun _ : ℕ=>P x) atTop (𝓝 (P x)) := tendsto_const_nhds
    have T := ((hx.sub C).pow 2).min B₀
    simpa only [A,E,sub_self,zero_pow (by decide : (2:ℕ)≠0),min_eq_left (pp x)] using T
  have a0 := tendsto_integral_of_dominated_convergence P mA iP aBd Y
  have A₀ : Tendsto (fun n=>∫ x,A n x) atTop (𝓝 0) := by simpa only [integral_zero] using a0
  have b0 := (normalized_mollification_positive_L1 R buf ju (fun x=>sq_nonneg (u x))).const_mul 2
  have B₀ : Tendsto (fun n=>∫ x,B n x) atTop (𝓝 0) := by
    simpa only [B,integral_const_mul,mul_zero] using b0
  refine ⟨iE,?_⟩
  apply squeeze_zero (fun n=>integral_nonneg (fun _=>sq_nonneg _)) _ (by simpa only [zero_add] using A₀.add B₀)
  intro n
  have Q := integral_mono (iE n) ((iA n).add (iB n)) (price n)
  change (∫ x,E n x ∂μ)≤∫ x,A n x+B n x ∂μ at Q
  rw [integral_add (iA n) (iB n)] at Q
  exact Q

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_normalized_mollification_strong_L2
