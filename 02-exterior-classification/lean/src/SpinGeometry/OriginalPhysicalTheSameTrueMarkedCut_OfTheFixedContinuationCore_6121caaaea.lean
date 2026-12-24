import C30RSeatSpin.OriginalPhysicalTheSameActualRetainedFilledPageSuppliesItsOriginalComparisonLAndAllTrueUnchangedContactRoomsR6
import C30RSeatSpin.OriginalPhysicalTheSameActualCutOnTheTrueRetainedPageHasExactlyItsPhysicalComparisonSpheresR2

/-! The compact connected comparison core of one actual filled graph
comes from the same fixed marked cut in its real retained positive page.
The conformal L and all unchanged chart tests are read from that page.
The original AF and inner sphere estimates feed its exact frontier,
so there is no independently chosen core, boundary or comparison L. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix MeasureTheory
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {M S B I : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel B]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [IsManifold CutModel ∞ B]
  [T2Space B] [CompactSpace B] [PreconnectedSpace B] [Nonempty B]
  [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
  [Fintype I] {Y : I→Type*} [∀ i,TopologicalSpace (Y i)]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- The literal same-page comparison inputs to the positive interval.
All known prices are of the same native graph at the same marked sphere.
No interior height, observer angle or auxiliary time is supplied here. -/
theorem c30rTod2_the_same_registered_positive_page_and_its_original_cut_pay_the_continuation_core_geometry_and_the_actual_frontier_lapse
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (P : OpenPartialHomeomorph (C30RBase H) B) (J : Set ℝ) (JS : J⊆Icc (0:ℝ) 1)
    (e : ∀i,OpenPartialHomeomorph (C30RBase H) (ℝ×Y i)) (c : I→ℝ) {φ : I→ℝ→ℝ}
    (S₀ : C30RTod5SamePhysicalCutRadius e c φ)
    (high : ∀ i,IsClosed {q : C30RBase H|q∈(e i).source∧c i≤(e i q).1})
    (sep : Pairwise (Disjoint on (fun i=>(e i).source)))
    (keep : c30rTod5SameOriginalCut e c⊆P.source)
    (raw : ∀ x∈H.outside,c30rOriginalF H x<1)
    (x₀ : B) (η : ℝ) :
    letI := H.actualOrbitChartedSpace
    let K := P '' c30rTod5SameOriginalCut e c
    let V := P.target
    let L := fun s b=>c30rTod2OriginalStationaryComparisonL D Q s (P.symm b)
    (∀ p∈P.source,∀ q∈P.source,q∈(extChartAt CutModel p).source→
      P q∈(A.chart (P p)).source ∧ A.chart (P p) (P q)=(extChartAt CutModel p) q ∧
      ∀ s∈J,∀ a : ℝ,(F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (a,(extChartAt CutModel p) q))=
        c30rGSharpFromOriginal D Q p s (actualAxisRepack.symm (a,(extChartAt CutModel p) q))) →
    (∀ s∈J,∀ u : B→ᵇℝ,C30RTod5ActualNormalizedSharpZero F x₀ s u→
      ∀ i (z : Y i),(c i,z)∈(e i).target →
      let x := P ((e i).symm (c i,z))
      let P₀ := actualFillingCenteredNativePressure A (F.nativeSharp s) 0 x (u∘(A.chart x).symm)
      let N_b := (L s x)^((1:ℝ)/3)/Real.sqrt P₀
      |N_b-(1+s)/2|≤η ∨ |N_b|≤η) →
    IsCompact K ∧ IsConnected K ∧ (frontier K).Nonempty ∧ IsOpen V ∧ K⊆V ∧
    ContinuousOn (fun z : ℝ×B=>L z.1 z.2) (J×ˢV) ∧
    (∀ s∈J,∀ x∈K,0<L s x) ∧
    (∀ s∈J,∀ x∈K,C30RTod5TrueUnchangedComparisonRoom D Q F L s x) ∧
    ∀ s∈J,∀ u : B→ᵇℝ,C30RTod5ActualNormalizedSharpZero F x₀ s u→
      ∀ x∈frontier K,
      let P₀ := actualFillingCenteredNativePressure A (F.nativeSharp s) 0 x (u∘(A.chart x).symm)
      let N_b := (L s x)^((1:ℝ)/3)/Real.sqrt P₀
      |N_b-(1+s)/2|≤η ∨ |N_b|≤η := by
  letI := H.actualOrbitChartedSpace
  intro K V L reads sphere
  obtain ⟨Kc,Kn,Kf,edge⟩ :=
    c30rTod2_the_same_original_cut_in_its_real_positive_page_is_connected_and_has_exactly_the_true_comparison_spheres_as_its_frontier
      e c S₀ high sep P keep
  have KV : K⊆V := by
    rintro x ⟨q,qK,rfl⟩
    exact P.map_source (keep qK)
  obtain ⟨Lc,Lp⟩ :=
    c30rTod2_the_original_L_pulled_to_the_same_actual_retained_page_is_positive_and_jointly_continuous D Q P J JS raw
  refine ⟨Kc,Kn,Kf,P.open_target,KV,Lc,fun s S x X=>Lp s S x (KV X),?_,?_⟩
  · intro s S x X
    obtain ⟨q,qK,rfl⟩ := X
    have qP := keep qK
    exact c30rTod2_the_same_registered_positive_source_center_pays_its_literal_unchanged_contact_room D Q A F P s q qP raw
      (fun r rP rE=>⟨(reads q qP r rP rE).1,(reads q qP r rP rE).2.1,(reads q qP r rP rE).2.2 s S⟩)
  · intro s S u us x X
    have X' : x∈⋃ i,(fun z : Y i=>P ((e i).symm (c i,z))) '' {z | (c i,z)∈(e i).target} := edge ▸ X
    obtain ⟨i,z,Z,rfl⟩ := mem_iUnion.mp X'
    exact sphere s S u us i z Z

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_registered_positive_page_and_its_original_cut_pay_the_continuation_core_geometry_and_the_actual_frontier_lapse

