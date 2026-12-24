import integration_tod3.SpinActualCoreL2Mass

/-! Elementary strong-L² estimates on the same coordinate
volume: subtraction, a finite true trace, and passage of the
square integral. These are used to close Newton comparison. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_strongL2_mass_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ℕ→X→ℝ) (g : X→ℝ)
    (I : ∀ n,MemLp (f n) 2 μ) (J : MemLp g 2 μ)
    (T : Tendsto (fun n=>∫ x,(f n x-g x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(f n x)^2 ∂μ) atTop (𝓝 (∫ x,(g x)^2 ∂μ)) := by
  have A := (actual_scalar_strong_L2_masses I J T).pow 2
  have E (u : X→ℝ) : (actualScalarL2Size μ u)^2=(∫ x,(u x)^2 ∂μ) := by
    unfold actualScalarL2Size
    exact Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))
  simpa only [E] using A

theorem actualGraph_strongL2_sub_same_measure {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : ℕ→X→ℝ) (u v : X→ℝ)
    (If : ∀ n,MemLp (f n) 2 μ) (Ig : ∀ n,MemLp (g n) 2 μ)
    (Iu : MemLp u 2 μ) (Iv : MemLp v 2 μ)
    (F : Tendsto (fun n=>∫ x,(f n x-u x)^2 ∂μ) atTop (𝓝 0))
    (G : Tendsto (fun n=>∫ x,(g n x-v x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,((f n x-g n x)-(u x-v x))^2 ∂μ) atTop (𝓝 0) := by
  have D (q : X→ℝ) (H : MemLp q 2 μ) : Integrable (fun x=>(q x)^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm H.aestronglyMeasurable).1 H
  have T := (F.const_mul 2).add (G.const_mul 2)
  have L : Tendsto (fun n=>2*(∫ x,(f n x-u x)^2 ∂μ)+2*(∫ x,(g n x-v x)^2 ∂μ)) atTop (𝓝 0) :=
    by simpa only [mul_zero,zero_add] using T
  apply squeeze_zero (fun _=>integral_nonneg (fun _=>sq_nonneg _)) _ L
  intro n
  let a := fun x=>2*(f n x-u x)^2
  let b := fun x=>2*(g n x-v x)^2
  have ia : Integrable a μ := (D (f n-u) ((If n).sub Iu)).const_mul _
  have ib : Integrable b μ := (D (g n-v) ((Ig n).sub Iv)).const_mul _
  have i : Integrable (fun x=>((f n x-g n x)-(u x-v x))^2) μ := D _ (((If n).sub (Ig n)).sub (Iu.sub Iv))
  have H := integral_mono i (ia.add ib) (fun x=>by
    change ((f n x-g n x)-(u x-v x))^2≤2*(f n x-u x)^2+2*(g n x-v x)^2
    nlinarith only [sq_nonneg ((f n x-u x)+(g n x-v x))])
  change _≤∫ x,a x+b x ∂μ at H
  unfold a b at H
  rw [integral_add ia ib,integral_const_mul,integral_const_mul] at H
  exact H

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_strongL2_mass_integral
#print axioms EMClassification.Tod4.actualGraph_strongL2_sub_same_measure
