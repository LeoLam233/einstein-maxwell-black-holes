import TOD6_HORIZON_MOSER_ACTUAL_LOG_VECTOR_TEST_R3

open Set Filter Function MeasureTheory
open scoped Topology BigOperators RealInnerProductSpace
namespace EMClassification
noncomputable section

theorem horizon_toLp_aestronglyMeasurable_coords
    (μ : Measure SpaceModel) (a : SpaceModel → Fin 3 → ℝ)
    (ha : ∀ i, AEStronglyMeasurable (fun x => a x i) μ) :
    AEStronglyMeasurable (fun x => (WithLp.toLp 2 (a x) : SpaceModel)) μ := by
  classical
  have hSum := Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin 3))
    (fun i _ => (ha i).smul (aestronglyMeasurable_const (b:=horizonWrittenBasis i)))
  convert hSum using 1
  funext x
  rw [Finset.sum_apply]
  exact ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (WithLp.toLp 2 (a x))).symm

theorem horizon_log_vector_data_aemeasurable
    (μ : Measure SpaceModel) (A : SpaceModel → Fin 3 → Fin 3 → ℝ)
    (b c : SpaceModel → Fin 3 → ℝ) (d v z : SpaceModel → ℝ)
    (hv : Continuous v) (τ : ℝ)
    (hA : ∀ i j, AEStronglyMeasurable (fun x => A x i j) μ)
    (hb : ∀ i, AEStronglyMeasurable (fun x => b x i) μ)
    (hc : ∀ i, AEStronglyMeasurable (fun x => c x i) μ)
    (hd : AEStronglyMeasurable d μ) :
    let D := fun x i => fderiv ℝ z x (horizonWrittenBasis i)
    let AD := fun x => horizonWrittenAD (A x) (fderiv ℝ z x)
    let J := fun x => horizonWrittenJ (b x) (v x) τ
    let B := fun x => (∑ i, ((AD x+J x) i+c x i)*D x i)-d x*v x/(v x+τ)
    AEStronglyMeasurable AD μ ∧ AEStronglyMeasurable J μ ∧ AEStronglyMeasurable B μ := by
  dsimp only
  let D := fun x i => fderiv ℝ z x (horizonWrittenBasis i)
  let AD := fun x => horizonWrittenAD (A x) (fderiv ℝ z x)
  let J := fun x => horizonWrittenJ (b x) (v x) τ
  have hD (i : Fin 3) : AEStronglyMeasurable (fun x => D x i) μ :=
    ((ContinuousLinearMap.apply ℝ ℝ (horizonWrittenBasis i)).continuous.measurable.comp
      (measurable_fderiv ℝ z)).aestronglyMeasurable
  have hAD₁ (i : Fin 3) : AEStronglyMeasurable (fun x => ∑ j, A x i j*D x j) μ := by
    convert Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin 3))
      (fun j _ => (hA i j).mul (hD j)) using 1
    funext x
    simp only [Finset.sum_apply,Pi.mul_apply]
  have hV := hv.aestronglyMeasurable (μ:=μ)
  have hDen : AEStronglyMeasurable (fun x => v x+τ) μ := hV.add aestronglyMeasurable_const
  have hJ₁ (i : Fin 3) : AEStronglyMeasurable (fun x => -(b x i*v x)/(v x+τ)) μ :=
    (((hb i).mul hV).neg.aemeasurable.div hDen.aemeasurable).aestronglyMeasurable
  refine ⟨horizon_toLp_aestronglyMeasurable_coords μ _ hAD₁,
    horizon_toLp_aestronglyMeasurable_coords μ _ hJ₁,?_⟩
  have hT : AEStronglyMeasurable (fun x => ∑ i, ((AD x+J x) i+c x i)*D x i) μ := by
    have hTerm (i : Fin 3) : AEStronglyMeasurable (fun x => (((AD x+J x) i)+c x i)*D x i) μ :=
      (((hAD₁ i).add (hJ₁ i)).add (hc i)).mul (hD i)
    convert Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin 3)) (fun i _ => hTerm i) using 1
    funext x
    rw [Finset.sum_apply]
  exact hT.sub (((hd.mul hV).aemeasurable.div hDen.aemeasurable).aestronglyMeasurable)

end
end EMClassification
#print axioms EMClassification.horizon_toLp_aestronglyMeasurable_coords
#print axioms EMClassification.horizon_log_vector_data_aemeasurable
