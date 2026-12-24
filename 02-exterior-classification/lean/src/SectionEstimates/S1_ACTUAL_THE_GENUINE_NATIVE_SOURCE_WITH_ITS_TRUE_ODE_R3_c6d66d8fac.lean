import TOD4_TOD5_S1_ACTUAL_THE_ACTUAL_FIRST_TEMPORAL_PRODUCT_RETAINS_ITS_REPARAMETRIZED_PHYSICAL_JET_AND_INVERSE_R2
import TOD4_TOD5_S1_ACTUAL_TWO_TRUE_ORIGINAL_VERTICAL_ARCS_HAVE_THE_SAME_NORMALIZED_ODE_GERM_WHEN_THEIR_LABELS_MEET_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace X]

set_option maxHeartbeats 2300000 in
/-- Pull the smooth actual first-temporal product back by the
very same labelled native inverse. The obtained open product
is in the original thickening and each of its verticals reads
the true native ODE there, so it can be compared with the
long and short quotient trajectories without merging labels. -/
theorem actualS1_the_true_native_temporal_product_lifts_as_one_actual_open_same_labelled_ODE_product
    (π : X→M) (τ : X→ℝ) (V : (p : M)→TVec p)
    (N : ActualS1PhysicalTemporalNativeRoom π τ V)
    (E : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel)
    (x : X) (xN : x∈N.U) (y : SpaceModel)
    (Q : (τ x,y)∈E.source) (eq : E (τ x,y)=N.nativeChart x)
    (clk : ∀ q∈E.source,τ (N.nativeChart.symm (E q))=q.1)
    (vel : ∀ q∈E.source,HasDerivAt (fun t=>E (t,q.2))
      (actualS1NativeTemporalVelocity τ V N.A N.p (E q)) q.1) :
    ∃ F : OpenPartialHomeomorph (ℝ×SpaceModel) X,
      (τ x,y)∈F.source ∧ F (τ x,y)=x ∧ F.target⊆N.U ∧
      ∀ q∈F.source,q∈E.source∧τ (F q)=q.1∧
        N.nativeChart (F q)=E q∧N.readsArc (fun t=>F (t,q.2)) q.1 := by
  let L := N.nativeChart
  let A := E.trans L.symm
  let J := A.source∩A ⁻¹' N.U
  have Jo : IsOpen J := A.continuousOn.isOpen_inter_preimage A.open_source N.openU
  let F := A.restrOpen J Jo
  let z : ℝ×SpaceModel := (τ x,y)
  have xL : x∈L.source := N.mem_nativeChart xN
  have zA : z∈A.source := by
    refine ⟨Q,?_⟩
    change E (τ x,y)∈L.target
    rw [eq]
    exact L.map_source xL
  have zval : A z=x := by change L.symm (E z)=x; rw [eq,L.left_inv xL]
  have zJ : z∈J := by
    refine ⟨zA,?_⟩
    change A z∈N.U
    rwa [zval]
  have zF : z∈F.source := ⟨zA,zJ⟩
  have S (q : ℝ×SpaceModel) (X : q∈F.source) : q∈E.source∧E q∈L.target∧F q∈N.U :=
    ⟨X.1.1,X.1.2,X.2.2⟩
  have eval (q : ℝ×SpaceModel) (X : q∈F.source) : L (F q)=E q :=
    L.right_inv (S q X).2.1
  refine ⟨F,zF,zval,?_,?_⟩
  · intro p P
    have R := (S (F.symm p) (F.map_target P)).2.2
    rwa [F.right_inv P] at R
  · intro q Q
    have T := S q Q
    refine ⟨T.1,clk q T.1,eval q Q,?_⟩
    change F q∈N.U∧HasDerivAt ((extChartAt STModel N.p)∘π∘fun t=>F (t,q.2))
      (actualS1NativeTemporalVelocity τ V N.A N.p ((extChartAt STModel N.p) (π (F q)))) q.1
    refine ⟨T.2.2,?_⟩
    have V' : extChartAt STModel N.p (π (F q))=E q :=
      (N.nativeChart_read T.2.2).symm.trans (eval q Q)
    rw [V']
    apply (vel q T.1).congr_of_eventuallyEq
    have c : Continuous (fun t : ℝ=>(t,q.2)) := continuous_id.prodMk continuous_const
    have E' : ∀ᶠ t in 𝓝 q.1,(t,q.2)∈F.source :=
      c.continuousAt.tendsto.eventually (F.open_source.eventually_mem (show (q.1,q.2)∈F.source from Q))
    exact E'.mono fun t X=>(N.nativeChart_read (S _ X).2.2).symm.trans (eval _ X)

end
end EMClassification
#print axioms EMClassification.actualS1_the_true_native_temporal_product_lifts_as_one_actual_open_same_labelled_ODE_product

