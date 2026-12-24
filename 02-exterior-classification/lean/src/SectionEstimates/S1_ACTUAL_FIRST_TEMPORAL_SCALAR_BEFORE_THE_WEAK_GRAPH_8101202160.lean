import TOD4_TOD5_S1_ACTUAL_COMPACT_SEPARATED_PATH_SYSTEM_PRODUCES_THE_C30R_LOCAL_TEMPORAL_FUNCTION_WITH_ITS_NATIVE_WINDOWS_R6

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- First use of C30R's temporal construction on the original
truncated compact side, before the weak graph is made. No
canonical weak height and no marked old rim are used. -/
theorem ClassificationInput.actualS1_first_temporal_scalar_requires_only_true_width_and_keeps_its_native_windows
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (ε : ℝ) (ε0 : 0<ε)
    (O : Set M) (Oo : IsOpen O) (KT : ∀ y∈O,H.g y (V y) (V y)<0)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (π : X→M) (πc : Continuous π) (K Q : Set X) (Kc : IsCompact K) (KQ : K⊆Q)
    (QO : MapsTo π Q O)
    (boxes : ∀ x∈K,∃ E : OpenPartialHomeomorph X M,x∈E.source∧E.source⊆Q∧EqOn π E E.source)
    (S Z : Set M) (PK : MapsTo π Q S) (PZ : MapsTo π Q Z)
    (PT : ∀ y∈S,H.g y (V y) (V y)<0)
    (B : ℝ) (B0 : 0≤B)
    (cap : ∀ W : ActualS1WidenedFiniteUnitWord H V ε S,
      MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) Z→W.t W.n≤B) :
    ∃ (τ : X→ℝ) (J : Finset K) (E : K→OpenPartialHomeomorph X M) (p : K→M) (U : K→Set X),
      K⊆⋃ i∈J,U i ∧ (∀ i∈J,IsOpen (U i) ∧ U i⊆(E i).source ∧ EqOn π (E i) (E i).source ∧
        MapsTo π (U i) (extChartAt STModel (p i)).source ∧ U i⊆Q) ∧
      (∀ i∈J,ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ∘(E i).symm) ((E i) '' U i)) ∧
      ∀ i∈J,∀ x∈U i,∀ u : SpaceTimeModel,
        let e := extChartAt STModel (p i)
        let z := e (π x)
        let g := H.actualS1AuxiliaryWrittenMetric V (p i)
        let g₁ := coordTensor H.g (p i)
        chartB g z u u=1 → chartB g₁ z u u≤0 →
        chartB g₁ z u (writtenTime V (p i) z)≤0 →
        (1/2:ℝ)≤fderiv ℝ (τ∘(E i).symm∘e.symm) z u := by
  obtain ⟨τ,J,E,p,U,cov,Read,sm,margin,_,_⟩ :=
    H.actualS1_original_compact_thickening_temporal_function_keeps_its_true_native_windows
      V ε ε0 O Oo KT VS π πc K Q Kc KQ QO boxes ∅ ∅ ∅ ∅ isOpen_empty isOpen_empty isCompact_empty isCompact_empty
      (empty_subset _) (empty_subset _) (empty_subset _) (empty_subset _)
      S Z PK PZ PT B B0 cap (fun _ _ _ _ _ X=>X.elim)
  exact ⟨τ,J,E,p,U,cov,Read,sm,margin⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_first_temporal_scalar_requires_only_true_width_and_keeps_its_native_windows
