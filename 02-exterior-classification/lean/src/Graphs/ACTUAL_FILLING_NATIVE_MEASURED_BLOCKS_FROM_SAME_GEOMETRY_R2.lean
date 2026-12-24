import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ACTUAL_BLOCK_BOUNDS_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WRITTEN_PRINCIPAL_SMOOTH_R2

/-! The variational coefficient blocks are the true weighted
inverse induced metric on each actual partition support.
Their uniform coercivity is produced on that compact support,
rather than taken as a second unrelated matrix field. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [T2Space B]
  [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [Fintype ι] [Nonempty ι]

set_option maxHeartbeats 2100000 in
omit [ChartedSpace SpaceModel B] in
theorem actualFilling_native_measured_blocks_from_same_induced_inverse_and_partition
    (A H : ActualSpatialMetricAtlas B) (HC : ∀ p,H.chart p=A.chart p)
    (w : B→ℝ) (wS : Continuous w) (w₀ : ∀ x,0<w x)
    (p : ι→B) (β : ι→B→ℝ) (βS : ∀ j,tsupport (β j)⊆(A.chart (p j)).source)
    (ell : ∀ q y,y∈(A.chart q).target→∀ v : SpaceModel,v≠0 →
      0<(∑ i : Ix3,∑ j : Ix3,((H.metric q y)⁻¹) i j*v j*v i)) :
    let S := fun j=>tsupport (β j)
    ∃ κ>0,∃ K≥κ,∃ a : B→ι→Matrix Ix3 Ix3 ℝ,
      (∀ j,MeasurableSet (S j)) ∧ (∀ j i k,Measurable (fun x=>a x j i k)) ∧
      (∀ x j,x∈S j→a x j=w x • ((H.metric (p j) (A.chart (p j) x))⁻¹)) ∧
      (∀ x j,x∈S j→∀ i k,|a x j i k|≤K) ∧
      ∀ x j,x∈S j→∀ v : Ix3→ℝ,κ*(∑ i,(v i)^2)≤∑ i,∑ k,a x j i k*v k*v i := by
  intro S
  let a := fun x j=>w x • ((H.metric (p j) (A.chart (p j) x))⁻¹)
  have Sc (j : ι) : IsCompact (S j) := isCompact_univ.of_isClosed_subset
    (isClosed_tsupport _) (subset_univ _)
  have aC (j : ι) (i k : Ix3) : ContinuousOn (fun x=>a x j i k) (S j) := by
    let e := A.chart (p j)
    have jet : ContDiffOn ℝ ∞ (fun y=>((H.metric (p j) y)⁻¹) i k) e.target := by
      simpa only [HC] using actualMatrix_inverse_coefficient_contDiffOn (H.chart (p j)).target
        (H.metric (p j)) (H.metricSmooth (p j)) (fun y Y=>(H.metricPositive (p j) y Y).ne') i k
    have M : MapsTo e (S j) e.target := fun x X=>e.map_source (βS j X)
    exact wS.continuousOn.mul (jet.continuousOn.comp (e.continuousOn.mono (βS j)) M)
  have ap (x : B) (j : ι) (X : x∈S j) (v : SpaceModel) (V : v≠0) :
      0<(∑ i : Ix3,∑ k : Ix3,a x j i k*v k*v i) := by
    have E : (∑ i : Ix3,∑ k : Ix3,a x j i k*v k*v i)=
        w x*(∑ i : Ix3,∑ k : Ix3,((H.metric (p j) (A.chart (p j) x))⁻¹) i k*v k*v i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _=>?_ )
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _=>?_ )
      change ((w x)*((H.metric (p j) (A.chart (p j) x))⁻¹) i k)*v k*v i=_
      ring
    rw [E]
    exact mul_pos (w₀ x)
      (ell (p j) (A.chart (p j) x) ((A.chart (p j)).map_source (βS j X)) v V)
  obtain ⟨κ,hκ,K,hK,c,cM,cr,cb,ce⟩ := actualFilling_same_compact_matrix_family_native_block_prices S Sc a aC ap
  exact ⟨κ,hκ,K,hK,c,fun j=>(isClosed_tsupport (β j)).measurableSet,cM,cr,cb,ce⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_measured_blocks_from_same_induced_inverse_and_partition
