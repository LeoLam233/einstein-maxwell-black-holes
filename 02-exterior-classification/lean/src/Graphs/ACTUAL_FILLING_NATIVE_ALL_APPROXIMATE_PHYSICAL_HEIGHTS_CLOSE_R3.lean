import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_FIXED_JETS_POINT_NORMALIZATION_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CLOSED_JET_SLOTS_POINT_PRICES_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_LARGE_HOLDER_LINEAR_EQUATION_CLOSED_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_POINT_CENTERED_LIMIT_IDENTIFIES_VARIATIONAL_R3

/-! Closing the native smooth approximation uses one sequence
of the original compact variational inverse. It preserves the
same physical load equation at full C² order, and identifies
the point-normalized output with the same L² inverse. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B] [Finite ι]

set_option maxHeartbeats 3100000 in
theorem actualFilling_close_compact_Holder_inverse_from_same_smooth_heights
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (T : ActualFillingHolderAtlas B ι) (K : ∀ i,IsCompact (T.core i))
    (x₀ : B) (α C : ℝ) (α₀ : 0<α) (C₀ : 0≤C)
    (P : ι→SpaceModel→Matrix Ix3 Ix3 ℝ) (b : ι→Ix3→SpaceModel→ℝ) (ρ : ι→SpaceModel→ℝ)
    (V : Lp ℝ 2 A.volume→L[ℝ] Lp ℝ 2 A.volume)
    (F : ℕ→B→ℝ) (f : B→ᵇℝ) (FL : TendstoUniformly F f atTop)
    (FM : ∀ n,MemLp (F n) 2 A.volume) (L : ℝ) (L₀ : 0≤L)
    (Fb : ∀ n x,|F n x|≤L) (fb : ∀ x,|f x|≤L)
    (u : ℕ→B→ᵇℝ) (u₀ : ∀ n,(∫ x,u n x ∂A.volume)=0)
    (uV : ∀ n,(u n:B→ℝ)=ᵐ[A.volume] ((V ((FM n).toLp (F n))):B→ℝ))
    (ub : ∀ n,‖u n‖≤C)
    (uC : ∀ n i,ContDiffOn ℝ 2 (u n∘(T.chart i).symm) (T.chart i).target)
    (uH : ∀ n i,ActualGraphLocalScalarHolderBound (T.core i) α C (u n∘(T.chart i).symm))
    (uJ : ∀ n i j,ActualGraphLocalScalarHolderBound (T.core i) α C (graphDir (endUnitAxis j) (u n∘(T.chart i).symm)))
    (uK : ∀ n i j k,ActualGraphLocalScalarHolderBound (T.core i) α C
      (fun y=>graphCoreHessian (u n∘(T.chart i).symm) y j k))
    (eq : ∀ n i y,y∈interior (T.core i)→
      let z := u n∘(T.chart i).symm
      actualNewtonMatrixContraction (P i) (graphCoreHessian z) y=
        actualGraphDriftCorrectedLoad (fun t=>ρ i t*F n ((T.chart i).symm t)) (b i) z y)
    (vol : 0<A.volume.real univ) :
    ∃ q : ActualFillingNormalizedHolderDomain T α x₀,
      (∀ x,|q.val.1 x|≤2*C) ∧
      actualFillingSubtractPhysicalMean A.volume q.val.1=ᵐ[A.volume]
        ((V ((actualFilling_boundedContinuous_physical_memLp A.volume f).toLp f)):B→ℝ) ∧
      ∀ i y,y∈interior (T.core i)→
        let z := q.val.1∘(T.chart i).symm
        actualNewtonMatrixContraction (P i) (graphCoreHessian z) y=
          actualGraphDriftCorrectedLoad (fun t=>ρ i t*f ((T.chart i).symm t)) (b i) z y := by
  choose w w₀ wH wJ wK same using fun n=>
    actualFilling_native_written_fixed_jets_after_point_normalization T α C C₀ x₀ (u n) (ub n)
      (uC n) (uH n) (uJ n) (uK n)
  have price (n : ℕ) := actualFilling_native_Holder_slot_prices_from_true_physical_reads T α C (2*C)
    (by linarith only [C₀]) x₀ (w n) (u n) (wH n) (uJ n) (uK n) (wJ n) (wK n)
  have wEq (n : ℕ) (i : ι) (y : SpaceModel) (Y : y∈interior (T.core i)) :
      let z := (w n).val.1∘(T.chart i).symm
      actualNewtonMatrixContraction (P i) (graphCoreHessian z) y=
        actualGraphDriftCorrectedLoad (fun t=>ρ i t*F n ((T.chart i).symm t)) (b i) z y := by
    have h := same n i y (T.core_in_target i (interior_subset Y))
    unfold actualNewtonMatrixContraction actualGraphDriftCorrectedLoad
    simp only [h.1,h.2]
    exact eq n i y Y
  obtain ⟨r,q,rM,qL,qEq⟩ := actualFilling_big_Holder_same_linear_equation_closed_under_physical_load_limit
    T x₀ α (2*C) α₀ (mul_nonneg (by norm_num) C₀) K P b w
    (fun n=>(price n).1) (fun n=>(price n).2) F f FL ρ wEq
  have qL' : TendstoUniformly (fun n x=>u (r n) x-u (r n) x₀) q.val.1 atTop := by
    have E : (fun n x=>(w (r n)).val.1 x)=(fun n x=>u (r n) x-u (r n) x₀) :=
      funext (fun n=>funext (w₀ (r n)))
    rwa [E] at qL
  have b' (x : B) : |q.val.1 x|≤2*C := by
    have T₀ := (qL'.tendsto_at x).abs
    refine le_of_tendsto T₀ (Eventually.of_forall ?_)
    intro n
    have X (t : B) : |u (r n) t|≤C := by
      rw [←Real.norm_eq_abs]
      exact ((u (r n)).norm_coe_le_norm t).trans (ub (r n))
    exact (abs_sub _ _).trans (by linarith only [X x,X x₀])
  let q' : B→ᵇℝ := q.val.1-
    BoundedContinuousFunction.const B ((∫ y,q.val.1 y ∂A.volume)/A.volume.real univ)
  have q'R : (q':B→ℝ)=actualFillingSubtractPhysicalMean A.volume q.val.1 := rfl
  have q'M (x : B) : |actualFillingSubtractPhysicalMean A.volume q.val.1 x|≤4*C := by
    have N : ‖q.val.1‖≤2*C := (BoundedContinuousFunction.norm_le (mul_nonneg (by norm_num) C₀)).2
      (fun x=>by simpa only [Real.norm_eq_abs] using b' x)
    have m := (actualFilling_same_physical_mean_is_sup_contraction A.volume vol q.val.1).trans N
    exact (abs_sub _ _).trans (by linarith only [b' x,m])
  have G := actualFilling_same_continuous_weak_inverse_preserves_limit A.volume V F f FM
    (actualFilling_boundedContinuous_physical_memLp A.volume f) L L₀ Fb fb FL
  have E (n : ℕ) : (actualFilling_boundedContinuous_physical_memLp A.volume (u n)).toLp (u n:B→ℝ)=
      V ((FM n).toLp (F n)) := Lp.ext
        ((MemLp.coeFn_toLp (actualFilling_boundedContinuous_physical_memLp A.volume (u n))).trans (uV n))
  have G' := G.comp rM.tendsto_atTop
  have G'' : Tendsto (fun n=>(actualFilling_boundedContinuous_physical_memLp A.volume (u (r n))).toLp
      (u (r n):B→ℝ)) atTop (𝓝 (V ((actualFilling_boundedContinuous_physical_memLp A.volume f).toLp f))) := by
    change Tendsto (fun n=>V ((FM (r n)).toLp (F (r n)))) atTop
      (𝓝 (V ((actualFilling_boundedContinuous_physical_memLp A.volume f).toLp f))) at G'
    simpa only [E] using G'
  have qV := actualFilling_uniform_point_centered_limit_reads_same_variational_L2 A.volume vol
    (fun n=>u (r n)) q.val.1 q' (fun n=>u (r n) x₀) (4*C) (mul_nonneg (by norm_num) C₀)
    qL' (fun n x=>by
      rw [←Real.norm_eq_abs]
      exact (((u (r n)).norm_coe_le_norm x).trans (ub (r n))).trans (by linarith only [C₀]))
    q'M (fun n=>u₀ (r n)) q'R _ G''
  exact ⟨q,b',qV,qEq⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_close_compact_Holder_inverse_from_same_smooth_heights
