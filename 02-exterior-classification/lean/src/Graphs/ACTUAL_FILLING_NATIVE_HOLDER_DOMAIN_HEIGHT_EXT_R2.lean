import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_CARRIER_SAME_FIRST_SECOND_READS_R2
import TOD4_GRAPH_ACTUAL_HOLDER_BANACH_BILINEAR_PRODUCT_R5

/-! On the genuine compact closed balls the exact C² jets
are determined by the one physical height. The boundary
values of every slot are fixed by continuity from the
interior, not chosen as arbitrary chart data. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric ContinuousLinearMap
open scoped Topology BoundedContinuousFunction ContDiff BigOperators
noncomputable section

theorem actualFilling_closed_positive_ball_open_core_is_dense
    (z : SpaceModel) (r : ℝ) (r₀ : 0<r) :
    closure {x : closedBall z r | x.val∈ball z r}=univ := by
  apply eq_univ_of_forall
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε ε₀
  let t := min (1/2:ℝ) (ε/(2*r))
  have t₀ : 0<t := lt_min (by norm_num) (by positivity)
  have t₁ : t≤1/2 := min_le_left _ _
  have t₂ : t*r≤ε/2 := by
    have h := (le_div_iff₀ (show 0<2*r by positivity)).mp (min_le_right (1/2:ℝ) (ε/(2*r)))
    linarith only [h]
  let y : SpaceModel := z+(1-t) • (x.val-z)
  have xy : x.val-y=t • (x.val-z) := by
    dsimp only [y]
    calc
      _ = (x.val-z)-(1-t) • (x.val-z) := by abel
      _ = (1-(1-t)) • (x.val-z) := by
        simpa only [one_smul] using (sub_smul (1:ℝ) (1-t) (x.val-z)).symm
      _ = _ := by ring_nf
  have yz : y-z=(1-t) • (x.val-z) := by dsimp only [y];abel
  have xz : ‖x.val-z‖≤r := by
    rw [←dist_eq_norm]
    exact x.property
  have inBall : y∈ball z r := by
    change dist y z<r
    rw [dist_eq_norm,yz,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith only [t₁])]
    exact (mul_le_mul_of_nonneg_left xz (by linarith only [t₁])).trans_lt
      (by nlinarith only [mul_pos r₀ t₀])
  refine ⟨⟨y,ball_subset_closedBall inBall⟩,inBall,?_⟩
  change dist x.val y<ε
  rw [dist_eq_norm,xy,norm_smul,Real.norm_eq_abs,abs_of_pos t₀]
  exact (mul_le_mul_of_nonneg_left xz t₀.le).trans_lt (t₂.trans_lt (by linarith only [ε₀]))

theorem actualFilling_closed_ball_Holder_slot_ext_from_interior
    {S : Set SpaceModel} (z : SpaceModel) (r : ℝ) (r₀ : 0<r) (sr : S=closedBall z r)
    (α : ℝ) (p q : actualGraphHolderSubmodule S α)
    (h : ∀ x : S,x.val∈interior S→p.val.1 x=q.val.1 x) :
    p=q := by
  subst S
  apply actualGraphHolderPair_ext_value α
  intro x
  let O := {y : closedBall z r | y.val∈ball z r}
  let E := {y : closedBall z r | p.val.1 y=q.val.1 y}
  have H : O⊆E := fun y Y=>h y (isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall Y)
  have e : IsClosed E := isClosed_eq p.val.1.continuous q.val.1.continuous
  apply closure_minimal H e
  rw [actualFilling_closed_positive_ball_open_core_is_dense z r r₀]
  exact mem_univ _

theorem actualFilling_holder_triple_ext_of_three_reads
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p q : ActualFillingHolderTriple V)
    (h : ∀ i,actualFillingHolderTripleProjection i p=actualFillingHolderTripleProjection i q) :
    p=q := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [actualFillingHolderTripleProjection] using h 0
  · simpa [actualFillingHolderTripleProjection] using h 1
  · simpa [actualFillingHolderTripleProjection] using h 2

variable {B ι : Type*} [TopologicalSpace B]

set_option maxHeartbeats 2600000 in
theorem actualFilling_native_Holder_domain_height_injective_on_true_closed_balls
    (A : ActualFillingHolderAtlas B ι)
    (K : ∀ i,∃ z : SpaceModel,∃ r>0,A.core i=closedBall z r)
    (α : ℝ) (α₀ : 0<α) (x₀ : B)
    (u v : ActualFillingNormalizedHolderDomain A α x₀) (H : ∀ x,u.val.1 x=v.val.1 x) :
    u=v := by
  have UV : u.val.1=v.val.1 := BoundedContinuousFunction.ext H
  apply Subtype.ext
  refine Prod.ext UV (funext ?_)
  intro i
  obtain ⟨z,r,r₀,rK⟩ := K i
  let a := (u.val.2 i).val
  let b := (v.val.2 i).val
  have V : a.1=b.1 := by
    apply actualGraphHolderPair_ext_value α
    intro x
    have U₀ := (actualFilling_holder_domain_same_physical_reads A α x₀ u).2 i x
    have V₀ := (actualFilling_holder_domain_same_physical_reads A α x₀ v).2 i x
    exact U₀.symm.trans ((H ((A.chart i).symm x.val)).trans V₀)
  have G (j : Ix3) : actualFillingLocalHolderFirst (A.core i) α j a=actualFillingLocalHolderFirst (A.core i) α j b := by
    apply actualFilling_closed_ball_Holder_slot_ext_from_interior z r r₀ rK α
    intro x X
    have Uj := (actualFilling_true_first_second_rows_of_same_normalized_holder_chart A α α₀ x₀ u i x.val X).1 j
    have Vj := (actualFilling_true_first_second_rows_of_same_normalized_holder_chart A α α₀ x₀ v i x.val X).1 j
    rw [UV] at Uj
    exact Uj.symm.trans Vj
  have J (j k : Ix3) : actualFillingLocalHolderSecond (A.core i) α j k a=actualFillingLocalHolderSecond (A.core i) α j k b := by
    apply actualFilling_closed_ball_Holder_slot_ext_from_interior z r r₀ rK α
    intro x X
    have Uj := (actualFilling_true_first_second_rows_of_same_normalized_holder_chart A α α₀ x₀ u i x.val X).2 k j
    have Vj := (actualFilling_true_first_second_rows_of_same_normalized_holder_chart A α α₀ x₀ v i x.val X).2 k j
    have D : graphCoreHessian (u.val.1∘(A.chart i).symm) x.val k j=
        graphCoreHessian (v.val.1∘(A.chart i).symm) x.val k j := by rw [UV]
    exact Uj.symm.trans (D.trans Vj)
  apply Subtype.ext
  refine Prod.ext V (Prod.ext ?_ ?_)
  · exact actualFilling_holder_triple_ext_of_three_reads a.2.1 b.2.1 G
  · refine actualFilling_holder_triple_ext_of_three_reads a.2.2 b.2.2 (fun i=>?_ )
    exact actualFilling_holder_triple_ext_of_three_reads
      (actualFillingHolderTripleProjection i a.2.2) (actualFillingHolderTripleProjection i b.2.2) (J i)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_closed_positive_ball_open_core_is_dense
#print axioms EMClassification.Tod4.actualFilling_native_Holder_domain_height_injective_on_true_closed_balls
