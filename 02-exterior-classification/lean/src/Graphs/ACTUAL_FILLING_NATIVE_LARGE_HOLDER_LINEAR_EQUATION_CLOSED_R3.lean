import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_ACTUAL_GLOBAL_JET_ASCOLI_R4
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_CARRIER_SAME_FIRST_SECOND_READS_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_LINEAR_EQUATION_JET_LIMIT_R2

/-! The Hölder-limit step for the true compact graph inverse.
One normalized height and every original written first and
second component have a common subsequence. The pointwise
equations on the actual chart interiors retain their full
drift against the same uniform physical load limit. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [Finite ι]

set_option maxHeartbeats 2100000 in
theorem actualFilling_big_Holder_same_linear_equation_closed_under_physical_load_limit
    (A : ActualFillingHolderAtlas B ι) (x₀ : B) (α C : ℝ) (α₀ : 0<α) (C₀ : 0≤C)
    (K : ∀ i,IsCompact (A.core i))
    (a : ι→SpaceModel→Matrix Ix3 Ix3 ℝ) (b : ι→Ix3→SpaceModel→ℝ)
    (u : ℕ→ActualFillingNormalizedHolderDomain A α x₀)
    (H : ∀ n i a x,|(actualFilling_closed_jet_ChIndex α ((u n).val.2 i) a).val.1 x|≤C)
    (Q : ∀ n i a x y,
      |(actualFilling_closed_jet_ChIndex α ((u n).val.2 i) a).val.1 x-
        (actualFilling_closed_jet_ChIndex α ((u n).val.2 i) a).val.1 y|≤C*(dist x y)^α)
    (f : ℕ→B→ℝ) (F : B→ℝ) (FL : TendstoUniformly f F atTop)
    (ρ : ι→SpaceModel→ℝ)
    (eq : ∀ n i y,y∈interior (A.core i)→
      let v := (u n).val.1∘(A.chart i).symm
      actualNewtonMatrixContraction (a i) (graphCoreHessian v) y=
        actualGraphDriftCorrectedLoad (fun x=>ρ i x*f n ((A.chart i).symm x)) (b i) v y) :
    ∃ r : ℕ→ℕ,∃ v : ActualFillingNormalizedHolderDomain A α x₀,
      StrictMono r ∧ TendstoUniformly (fun n x=>(u (r n)).val.1 x) v.val.1 atTop ∧
      ∀ i y,y∈interior (A.core i)→
        let q := v.val.1∘(A.chart i).symm
        actualNewtonMatrixContraction (a i) (graphCoreHessian q) y=
          actualGraphDriftCorrectedLoad (fun x=>ρ i x*F ((A.chart i).symm x)) (b i) q y := by
  obtain ⟨r,v,rM,vL,jL⟩ := actualFilling_actual_global_Holder_jet_compactness A x₀ α C α₀ C₀ K u H Q
  refine ⟨r,v,rM,vL,?_⟩
  intro i
  let O : Opens SpaceModel := ⟨interior (A.core i),isOpen_interior⟩
  let V := fun n=>(u (r n)).val.1∘(A.chart i).symm
  let Q := v.val.1∘(A.chart i).symm
  let Fn := fun n y=>ρ i y*f (r n) ((A.chart i).symm y)
  let F₀ := fun y=>ρ i y*F ((A.chart i).symm y)
  have first (y : SpaceModel) (Y : y∈O) (j : Ix3) :
      Tendsto (fun n=>graphDir (endUnitAxis j) (V n) y) atTop (𝓝 (graphDir (endUnitAxis j) Q y)) := by
    let x : A.core i := ⟨y,interior_subset Y⟩
    have h := ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.tendsto _).comp (jL i (.inr (.inl j)))
    change Tendsto (fun n=>(actualFillingLocalHolderFirst (A.core i) α j ((u (r n)).val.2 i).val).val.1 x) atTop
      (𝓝 ((actualFillingLocalHolderFirst (A.core i) α j (v.val.2 i).val).val.1 x)) at h
    have en (n : ℕ) := (actualFilling_true_first_second_rows_of_same_normalized_holder_chart A
      α α₀ x₀ (u (r n)) i y Y).1 j
    have e := (actualFilling_true_first_second_rows_of_same_normalized_holder_chart A α α₀ x₀ v i y Y).1 j
    change graphDir (endUnitAxis j) Q y=_ at e
    rw [e]
    have J : (fun n=>graphDir (endUnitAxis j) (V n) y)=
      (fun n=>(actualFillingLocalHolderFirst (A.core i) α j ((u (r n)).val.2 i).val).val.1 x) := funext en
    rw [J]
    exact h
  have second (y : SpaceModel) (Y : y∈O) (j k : Ix3) :
      Tendsto (fun n=>graphCoreHessian (V n) y j k) atTop (𝓝 (graphCoreHessian Q y j k)) := by
    let x : A.core i := ⟨y,interior_subset Y⟩
    have h := ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.tendsto _).comp (jL i (.inr (.inr (k,j))))
    change Tendsto (fun n=>(actualFillingLocalHolderSecond (A.core i) α k j ((u (r n)).val.2 i).val).val.1 x) atTop
      (𝓝 ((actualFillingLocalHolderSecond (A.core i) α k j (v.val.2 i).val).val.1 x)) at h
    have en (n : ℕ) := (actualFilling_true_first_second_rows_of_same_normalized_holder_chart A
      α α₀ x₀ (u (r n)) i y Y).2 j k
    have e := (actualFilling_true_first_second_rows_of_same_normalized_holder_chart A α α₀ x₀ v i y Y).2 j k
    change graphCoreHessian Q y j k=_ at e
    rw [e]
    have J : (fun n=>graphCoreHessian (V n) y j k)=
      (fun n=>(actualFillingLocalHolderSecond (A.core i) α k j ((u (r n)).val.2 i).val).val.1 x) := funext en
    rw [J]
    exact h
  have FL' (y : SpaceModel) (_ : y∈O) :
      Tendsto (fun n=>Fn n y) atTop (𝓝 (F₀ y)) :=
    (((FL.tendsto_at ((A.chart i).symm y)).comp rM.tendsto_atTop).const_mul (ρ i y))
  exact actualFilling_same_linear_hessian_equation_survives_jet_limit O (a i) (b i) V Fn Q F₀
    first second FL' (fun n y hy=>eq (r n) i y hy)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_big_Holder_same_linear_equation_closed_under_physical_load_limit