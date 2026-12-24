import TOD4_GRAPH_APPENDIX_ACTUAL_SCALED_WEAK_GAP_R3
import TOD4_GRAPH_ACTUAL_WEAK_DIFFERENCE_QUOTIENT_R2

/-! The real translated weak test works already for compactly
supported Lipschitz tests. Its differentiation is only asserted
where the original test really is differentiable. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_translated_rough_test_support (b : SpaceModel) (ψ : SpaceModel→ℝ) :
    tsupport (stationaryGraphTranslatedTest b ψ)⊆(fun y : SpaceModel=> -b+y) ⁻¹' tsupport ψ := by
  have C : Continuous (fun y : SpaceModel=> -b+y) := continuous_const.add continuous_id
  apply closure_minimal _ (isClosed_closure.preimage C)
  intro x hx
  exact subset_tsupport ψ hx

theorem actualGraph_translated_rough_test_lipschitz
    (b : SpaceModel) (ψ : SpaceModel→ℝ) (L : NNReal) (hψ : LipschitzWith L ψ) :
    LipschitzWith L (stationaryGraphTranslatedTest b ψ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have A := hψ.dist_le_mul (-b+x) (-b+y)
  simpa only [stationaryGraphTranslatedTest,dist_add_left] using A

theorem actualGraph_translated_rough_test_integral
    (F : SpaceModel→Ix3→ℝ) (S ψ : SpaceModel→ℝ) (b : SpaceModel)
    (L : NNReal) (hψ : LipschitzWith L ψ) :
    (∫ x,stationaryGraphWeakIntegrand (fun y=>F (b+y)) (fun y=>S (b+y)) ψ x)=
      ∫ x,stationaryGraphWeakIntegrand F S (stationaryGraphTranslatedTest b ψ) x := by
  let Q := stationaryGraphWeakIntegrand F S (stationaryGraphTranslatedTest b ψ)
  calc
    _ = ∫ x,Q (b+x) := by
      apply integral_congr_ae
      filter_upwards [hψ.ae_differentiableAt (μ:=(volume : Measure SpaceModel))] with x hx
      unfold Q stationaryGraphWeakIntegrand
      simp only [stationaryGraphTranslatedTest_actual_derivative b x _ ψ hx,
        stationaryGraphTranslatedTest,neg_add_cancel_left]
    _ = _ := integral_add_left_eq_self (μ:=volume) Q b

theorem actualGraph_rough_test_difference_quotient
    (F : SpaceModel→Ix3→ℝ) (S ψ : SpaceModel→ℝ) (b : SpaceModel) (h : ℝ)
    (L : NNReal) (hψ : LipschitzWith L ψ)
    (hW : Integrable (stationaryGraphWeakIntegrand F S ψ) ∧
      (∫ x,stationaryGraphWeakIntegrand F S ψ x)=0)
    (hWt : Integrable (stationaryGraphWeakIntegrand F S (stationaryGraphTranslatedTest b ψ)) ∧
      (∫ x,stationaryGraphWeakIntegrand F S (stationaryGraphTranslatedTest b ψ) x)=0) :
    (∫ x,stationaryGraphWeakIntegrand
      (fun y i=>(F (b+y) i-F y i)/h) (fun y=>(S (b+y)-S y)/h) ψ x)=0 := by
  let J := stationaryGraphWeakIntegrand F S ψ
  let Q := stationaryGraphWeakIntegrand F S (stationaryGraphTranslatedTest b ψ)
  let U := stationaryGraphWeakIntegrand (fun y=>F (b+y)) (fun y=>S (b+y)) ψ
  have hu : (∫ x,U x)=0 := (actualGraph_translated_rough_test_integral F S ψ b L hψ).trans hWt.2
  have I : Integrable U := by
    have i : Integrable (fun x=>Q (b+x)) :=
      ((measurePreserving_add_left (volume : Measure SpaceModel) b).integrable_comp_emb
        (Homeomorph.addLeft b).measurableEmbedding).mpr hWt.1
    refine i.congr ?_
    filter_upwards [hψ.ae_differentiableAt (μ:=(volume : Measure SpaceModel))] with x hx
    unfold U Q stationaryGraphWeakIntegrand
    simp only [stationaryGraphTranslatedTest_actual_derivative b x _ ψ hx,
      stationaryGraphTranslatedTest,neg_add_cancel_left]
  have hE (x : SpaceModel) :
      stationaryGraphWeakIntegrand
        (fun y i=>(F (b+y) i-F y i)/h) (fun y=>(S (b+y)-S y)/h) ψ x=
        h⁻¹*(U x-J x) := by
    let p := fun i : Ix3=>fderiv ℝ ψ x (endUnitAxis i)
    have q : (∑ i : Ix3,((F (b+x) i-F x i)/h)*p i)=
        h⁻¹*((∑ i : Ix3,F (b+x) i*p i)-(∑ i : Ix3,F x i*p i)) := by
      rw [←Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    change (∑ i : Ix3,((F (b+x) i-F x i)/h)*p i)+((S (b+x)-S x)/h)*ψ x=
      h⁻¹*(((∑ i : Ix3,F (b+x) i*p i)+S (b+x)*ψ x)-
        ((∑ i : Ix3,F x i*p i)+S x*ψ x))
    rw [q]
    ring
  rw [integral_congr_ae (Eventually.of_forall hE),integral_const_mul,
    integral_sub I hW.1,hu,hW.2,sub_self,mul_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_translated_rough_test_support
#print axioms EMClassification.Tod4.actualGraph_translated_rough_test_lipschitz
#print axioms EMClassification.Tod4.actualGraph_translated_rough_test_integral
#print axioms EMClassification.Tod4.actualGraph_rough_test_difference_quotient
