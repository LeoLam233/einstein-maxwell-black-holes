import TOD4_TOD5_S1_ACTUAL_THICKENED_WEAK_SUPPORT_SAME_TWO_LABEL_FIBERS_AND_WIDER_SIGN_BANDS_R5
import TOD4_TOD5_S1_ACTUAL_THE_SIGNED_TEMPORAL_SMOOTHING_RETAINS_ITS_ACTUAL_PHYSICAL_COORDINATE_SOURCE_ON_EVERY_CLOSED_CLOCK_ROOM

open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]
  [MetricSpace X] [LocallyCompactSpace X]

set_option maxHeartbeats 2300000 in
/-- The genuine canonical weak graph's two original labels and
their old-side buffers pay the prescribed signs of one temporal
function on its separated thickening. The width, path supremum
and radial regularization are all constructed; the assumption
about the existing thickening's projection is only the original
local inverse charts. -/
theorem ClassificationInput.actualS1_canonical_weak_graph_has_its_own_original_two_sign_temporal_function_in_true_coordinate_sources
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (Aa : a∈H.cutInExterior)
    (S0 : ActualS1RetainedOriginalSides H a)
    (V : (x : M)→TVec x) (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (K Z O : Set M) (KC : IsCompact K) (ZK : Z⊆K) (ZO : Z⊆O)
    (Oo : IsOpen O) (OT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VF : ∀ x∈K,FutureTimelike H.g H.timeDirection x (V x))
    (ε B : ℝ) (ε0 : 0<ε)
    (cap : ∀ W : ActualS1WidenedFiniteUnitWord H V ε K,
      MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) Z→W.t W.n<B)
    (L : Set (ActualS1OriginalLabel H)) (i : L→X) (IE : IsClosedEmbedding i) (π : X→M) (πc : Continuous π)
    (read : ∀ x : L,π (i x)=x.val.point) (LG : L⊆actualS1OriginalLabelledWeakSupport H a S0)
    (Kc : IsCompact (range i)) (C A₀ A₁ : Set X) (Cc : IsCompact C) (KCx : range i⊆interior C)
    (PC : MapsTo π C Z) (A₀c : IsCompact A₀) (A₁c : IsCompact A₁)
    (A₀K : A₀⊆range i) (A₁K : A₁⊆range i) (AD : Disjoint A₀ A₁)
    (left : ∀ x : L,i x∈A₀→x.val∈actualS1OriginalLabelledOldSideBand H a S0.future)
    (right : ∀ x : L,i x∈A₁→x.val∈actualS1OriginalLabelledOldSideBand H a S0.past)
    (inverse : ∀ x∈range i,∃ E : OpenPartialHomeomorph X M,x∈E.source∧EqOn π E E.source) :
    ∃ (τ : X→ℝ) (J : Finset (range i)) (E : (range i)→OpenPartialHomeomorph X M)
      (p : (range i)→M) (U : (range i)→Set X),
      range i⊆⋃ j∈J,U j ∧ (∀ j∈J,IsOpen (U j) ∧ U j⊆(E j).source ∧ MapsTo π (closure (U j)) (extChartAt STModel (p j)).source ∧ EqOn π (E j) (E j).source) ∧
      (∀ j∈J,ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ∘(E j).symm) ((E j) '' U j)) ∧
      (∀ j∈J,∀ x∈U j,∀ u : SpaceTimeModel,
        let e := extChartAt STModel (p j)
        let z := e (π x)
        let g := H.actualS1AuxiliaryWrittenMetric V (p j)
        let g₁ := coordTensor H.g (p j)
        chartB g z u u=1 → chartB g₁ z u u≤0 →
        chartB g₁ z u (writtenTime V (p j) z)≤0 →
        (1/2:ℝ)≤fderiv ℝ (τ∘(E j).symm∘e.symm) z u) ∧
      (∀ x∈A₀,0<τ x)∧(∀ x∈A₁,τ x<0) := by
  obtain ⟨C',F',P',e,e0,eε,_,KQ,CC,_,_,AF,AP,_,no⟩ :=
    H.actualS1_canonical_weak_support_excludes_all_wider_bridges_in_one_true_source_neighbourhood
      a Aa S0 V VS K Z KC ZK VF ε B ε0 cap L i IE π πc read LG Kc C A₀ A₁ Cc KCx PC A₀c A₁c A₀K A₁K AD left right
  let Q := interior C'
  have Qc : Q⊆C := interior_subset.trans CC
  have QZ : MapsTo π Q Z := fun _ X=>PC (Qc X)
  have QT : MapsTo π Q O := QZ.mono_right ZO
  have boxes (x : X) (xK : x∈range i) :
      ∃ E : OpenPartialHomeomorph X M,x∈E.source∧E.source⊆Q∧EqOn π E E.source := by
    obtain ⟨E,XE,Eπ⟩ := inverse x xK
    let A := E.restrOpen Q isOpen_interior
    have G : A.source=E.source∩Q := rfl
    refine ⟨A,G.symm ▸ ⟨XE,KQ xK⟩,fun _ P=>?_,fun y Y=>?_⟩
    · rw [G] at P
      exact P.2
    · apply Eπ
      rw [G] at Y
      exact Y.1
  have KT (x : M) (X : x∈K) : H.g x (V x) (V x)<0 := (VF x X).1
  have cap' (W : ActualS1WidenedFiniteUnitWord H V e K)
      (Y : MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) Z) : W.t W.n≤max B 0 :=
    (cap (W.sameWordWiderAperture e0.le eε KT) Y).le.trans (le_max_left _ _)
  exact H.actualS1_original_compact_thickening_with_true_width_cap_and_sign_bands_has_a_temporal_function_in_its_actual_native_coordinates
    V e e0 O Oo OT VS π πc (range i) Q Kc KQ QT boxes (interior P') (interior F') A₁ A₀
    isOpen_interior isOpen_interior A₁c A₀c AP AF A₁K A₀K K Z (QZ.mono_right ZK) QZ KT
    (max B 0) (le_max_right _ _) cap'
    (fun W c C X E F P=>no W c C (X.mono_right interior_subset) E (interior_subset F) (interior_subset P))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_canonical_weak_graph_has_its_own_original_two_sign_temporal_function_in_true_coordinate_sources
