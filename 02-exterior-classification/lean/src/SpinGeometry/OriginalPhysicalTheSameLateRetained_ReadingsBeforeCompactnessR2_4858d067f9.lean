import C30RTod5TheSameSharpComparisonRoomsActuallyGiveEveryOriginalMovingMaximalGermR3

/-! In the cofinal s→0 argument every local comparison uses one
actual original quotient chart. Its retained positive pages in the
varying filled manifolds provide the literal height and the metric
in the same chart; the source label is not reselected. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- The true registered positive pages of different cofinal fillings
give the three same-original-chart reads used in the local compactness
theorem. The total height is merely the original positive-page read;
nothing about it outside retained pages is used. -/
theorem c30rTod2_the_exact_cofinal_positive_pages_supply_one_fixed_original_chart_with_its_literal_height_and_all_true_stationary_tensor_slots
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (Y : ℕ→Type*) [∀ n,TopologicalSpace (Y n)] [∀ n,T2Space (Y n)]
    [∀ n,ChartedSpace SpaceModel (Y n)] [∀ n,IsManifold CutModel ∞ (Y n)]
    (A : ∀ n,ActualSpatialMetricAtlas (Y n)) (F : ∀ n,ActualFillingNativeADMAtlas (A n))
    (P : ∀ n,OpenPartialHomeomorph (C30RBase H) (Y n))
    (h : ∀ n,Y n→ᵇℝ) (s : ℕ→ℝ)
    (O : Set (C30RBase H)) (Oo : IsOpen O) (N : ℕ)
    (common : ∀ n≥N,O⊆(P n).source) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    (∀ n≥N,∀ p∈O,∀ q∈O,q∈(extChartAt CutModel p).source→
      P n q∈((A n).chart (P n p)).source ∧
      (A n).chart (P n p) (P n q)=(extChartAt CutModel p) q ∧
      ∀ t : ℝ,(F n).metricAt (s n) (P n p) (actualAxisRepack.symm (t,(extChartAt CutModel p) q))=
        c30rGSharpFromOriginal D Q p (s n) (actualAxisRepack.symm (t,(extChartAt CutModel p) q))) →
    let u : ℕ→C30RBase H→ℝ := fun n q=>h n (P n q)
    ∀ p∈O,∃ V : Set SpaceModel,IsOpen V ∧ c30rModelCenter H p∈V ∧
      V⊆(extChartAt CutModel p).target ∧ MapsTo (extChartAt CutModel p).symm V O ∧
      ∀ n≥N,
      MapsTo (extChartAt CutModel p).symm V (P n).source ∧
      V⊆((A n).chart (P n p)).target ∧
      EqOn (c30rNativeHeight H (u n) p) (h n∘((A n).chart (P n p)).symm) V ∧
      ∀ t y,y∈V→
        c30rGSharpFromOriginal D Q p (s n) (actualAxisRepack.symm (t,y))=
          (F n).metricAt (s n) (P n p) (actualAxisRepack.symm (t,y)) := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro rooms u p PO
  let e := extChartAt CutModel p
  let V := e.target∩e.symm ⁻¹' O
  have Vo : IsOpen V :=
    (continuousOn_extChartAt_symm (I:=CutModel) p).isOpen_inter_preimage (isOpen_extChartAt_target (I:=CutModel) p) Oo
  have ps : p∈e.source := mem_extChartAt_source p
  have xV : c30rModelCenter H p∈V := by
    change e p∈V
    exact ⟨e.map_source ps,by change e.symm (e p)∈O; rw [e.left_inv ps]; exact PO⟩
  refine ⟨V,Vo,xV,inter_subset_left,(fun y Y=>Y.2),?_⟩
  intro n nN
  let j := (A n).chart (P n p)
  have read (y : SpaceModel) (Yv : y∈V) :
      P n (e.symm y)∈j.source ∧ j (P n (e.symm y))=y ∧
      ∀ t : ℝ,(F n).metricAt (s n) (P n p) (actualAxisRepack.symm (t,y))=
        c30rGSharpFromOriginal D Q p (s n) (actualAxisRepack.symm (t,y)) := by
    have S : e.symm y∈e.source := e.map_target Yv.1
    have T := rooms n nN p PO (e.symm y) Yv.2 S
    change P n (e.symm y)∈j.source ∧ j (P n (e.symm y))=e (e.symm y) ∧
      ∀ t : ℝ,(F n).metricAt (s n) (P n p) (actualAxisRepack.symm (t,e (e.symm y)))=
        c30rGSharpFromOriginal D Q p (s n) (actualAxisRepack.symm (t,e (e.symm y))) at T
    rwa [e.right_inv Yv.1] at T
  refine ⟨(fun y Yv=>common n nN Yv.2),?_,?_,?_⟩
  · intro y Yv
    exact (read y Yv).2.1 ▸ j.map_source (read y Yv).1
  · intro y Yv
    change h n (P n (e.symm y))=h n (j.symm y)
    have J : j.symm y=P n (e.symm y) := by
      exact (congrArg (j.symm:SpaceModel→Y n) (read y Yv).2.1).symm.trans
        (j.left_inv (read y Yv).1)
    rw [J]
  · intro t y Yv
    exact ((read y Yv).2.2 t).symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_exact_cofinal_positive_pages_supply_one_fixed_original_chart_with_its_literal_height_and_all_true_stationary_tensor_slots
