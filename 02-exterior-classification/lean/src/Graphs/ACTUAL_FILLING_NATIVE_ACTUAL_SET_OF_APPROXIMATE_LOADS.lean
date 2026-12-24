import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_FULL_PHYSICAL_HOLDER_LOAD_APPROX_R5
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_UNIFORM_APPROX_TRUE_MEAN_NORMALIZE_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WINDOW_PRODUCTION_AND_DENSITY

/-! Approximate the same large-Hölder load in the exact
mean-zero physical volume, with linear price for both its
global height and its weighted written loads in the native
Schauder windows. The receiving balls are chosen before f. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B ι κ : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [SecondCountableTopology B] [IsManifold CutModel ∞ B]
  [Nonempty B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [Fintype κ]

set_option maxHeartbeats 2300000 in
theorem actualFilling_same_physical_load_uniform_smooth_weighted_windows
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (T : ActualFillingHolderAtlas B ι)
    (α : ℝ) (α₀ : 0<α) (α₁ : α≤1)
    (eC : ∀ i,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (T.chart i) (T.chart i).source)
    (eI : ∀ i,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (T.chart i).symm (T.chart i).target)
    (he : ∀ z,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart z).symm (A.chart z).target)
    (p : κ→B) (R : κ→ℝ) (R₁ : ∀ k,R k≤1/2)
    (inside : ∀ k,closedBall (A.chart (p k) (p k)) (R k)⊆(A.chart (p k)).target)
    (ρ : κ→SpaceModel→ℝ) (M : κ→ℝ) (M₀ : ∀ k,0≤M k)
    (Mρ : ∀ k,ActualGraphLocalScalarHolderBound (closedBall (A.chart (p k) (p k)) (R k)) α (M k) (ρ k)) :
    ∃ C>0,∀ (f : B→ᵇℝ) (L : ℝ),0≤L→
      (∫ x,f x ∂A.volume)=0→
      (∀ i,ActualGraphLocalScalarHolderBound (T.core i) α L (f∘(T.chart i).symm)) →
      ∃ F : ℕ→B→ℝ,
        (∀ n,F n∈actualFillingSmoothMeanZeroCore A.volume) ∧ TendstoUniformly F f atTop ∧
        (∀ n x,|F n x|≤C*L) ∧
        ∀ n k,ActualGraphLocalScalarHolderBound (closedBall (A.chart (p k) (p k)) (R k)) α (C*L)
          (fun y=>ρ k y*F n ((A.chart (p k)).symm y)) := by
  let E := fun k=>A.chart (p k)
  let K := fun k=>closedBall (E k (p k)) (R k)
  obtain ⟨P,P₀,approx⟩ := actualFilling_native_actual_full_Holder_load_uniform_smooth_approximation
    T α α₀ α₁ eC eI E K (fun k=>he (p k)) inside (fun _=>isCompact_closedBall _ _)
    (fun _=>convex_closedBall _ _) (fun k=>actualGraph_compact_ball_diameter_at_most_one _ _ (R₁ k))
  let J := ∑ k : κ,M k
  have J₀ : 0≤J := Finset.sum_nonneg (fun k _=>M₀ k)
  let C := 1+2*P+4*J*P
  have Cpos : 0<C := by dsimp [C]; positivity
  have A₀ : 2*P≤C := by dsimp [C]; nlinarith only [mul_nonneg J₀ P₀]
  have A₁ (i : κ) : 2*M i*(2*P)≤C := by
    classical
    have h : M i≤J := Finset.single_le_sum (fun k _=>M₀ k) (Finset.mem_univ i)
    dsimp [C]
    nlinarith only [mul_le_mul_of_nonneg_right h P₀,P₀]
  refine ⟨C,Cpos,?_⟩
  intro f L L₀ f₀ fm
  obtain ⟨u,uS,uL,uB,uH⟩ := approx f L L₀ fm
  obtain ⟨F₀,FL,FB,FH⟩ := actualFilling_same_Holder_load_approximants_after_true_physical_mean
    A K (fun i=>(E i).symm) f f₀ u uS uL α (P*L) (mul_nonneg P₀ L₀) uB uH
  let F := fun n=>actualFillingSubtractPhysicalMean A.volume (u n)
  refine ⟨F,F₀,FL,fun n x=>(FB n x).trans ?_,?_⟩
  · change 2*(P*L)≤C*L
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right A₀ L₀
  · intro n k
    have Pp := actualGraph_local_scalar_Holder_product (K k) α (M k) (2*(P*L)) (M₀ k)
      (mul_nonneg (by norm_num) (mul_nonneg P₀ L₀)) (ρ k) (F n∘(E k).symm) (Mρ k) (FH n k)
    refine actualGraph_Holder_local_mono_constant _ _ _ _ ?_ _ Pp
    calc
      _ = (2*M k*(2*P))*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (A₁ k) L₀

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_physical_load_uniform_smooth_weighted_windows
