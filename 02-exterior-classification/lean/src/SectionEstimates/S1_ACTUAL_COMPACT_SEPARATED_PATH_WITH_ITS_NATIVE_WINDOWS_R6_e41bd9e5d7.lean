import TOD4_TOD5_S1_ACTUAL_SEPARATED_NATIVE_TEMPORAL_SUPREMUM_HAS_TRUE_GROWTH_AND_BOTH_OLD_SIGN_BANDS_R6
import TOD4_TOD5_S1_ACTUAL_ONE_SMOOTH_SEPARATED_TIME_VALUE_HAS_THE_ORIGINAL_CAUSAL_MARGIN_AND_BOTH_SIGNS_R5
import TOD4_TOD5_S1_ACTUAL_COMPACT_SEPARATED_SOURCE_PRODUCES_ITS_OWN_FINITE_NATIVE_BOREL_COVER

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2300000 in
/-- C30R's local temporal lemma on one actual separated thickening.
The compact-width arguments supply the bound and the required true
lifted sign separation. The rough supremum and all subsequent
smoothings are constructed from it, rather than assumed. -/
theorem ClassificationInput.actualS1_original_compact_thickening_temporal_function_keeps_its_true_native_windows
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (ε : ℝ) (ε0 : 0<ε)
    (O : Set M) (Oo : IsOpen O) (KT : ∀ y∈O,H.g y (V y) (V y)<0)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (π : X→M) (πc : Continuous π) (K Q : Set X) (Kc : IsCompact K) (KQ : K⊆Q)
    (QO : MapsTo π Q O)
    (boxes : ∀ x∈K,∃ E : OpenPartialHomeomorph X M,x∈E.source∧E.source⊆Q∧EqOn π E E.source)
    (P F AP AF : Set X) (Po : IsOpen P) (Fo : IsOpen F)
    (Pc : IsCompact AP) (Fc : IsCompact AF) (PP : AP⊆P) (FF : AF⊆F)
    (KP : AP⊆K) (KF : AF⊆K)
    (S Z : Set M) (PK : MapsTo π Q S) (PZ : MapsTo π Q Z)
    (PT : ∀ y∈S,H.g y (V y) (V y)<0)
    (B : ℝ) (B0 : 0≤B)
    (cap : ∀ W : ActualS1WidenedFiniteUnitWord H V ε S,
      MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) Z→W.t W.n≤B)
    (sep : ∀ (W : ActualS1WidenedFiniteUnitWord H V ε S) (c : ℝ→X),
      Continuous c→MapsTo c (Icc (0:ℝ) (W.t W.n)) Q→
      EqOn (π∘c) W.curve (Icc (0:ℝ) (W.t W.n))→c 0∈F→c (W.t W.n)∉P) :
    ∃ (τ : X→ℝ) (J : Finset K) (E : K→OpenPartialHomeomorph X M) (p : K→M) (U : K→Set X),
      K⊆⋃ i∈J,U i ∧ (∀ i∈J,IsOpen (U i) ∧ U i⊆(E i).source ∧ EqOn π (E i) (E i).source ∧
        MapsTo π (U i) (extChartAt STModel (p i)).source ∧ U i⊆Q) ∧
      (∀ i∈J,ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ∘(E i).symm) ((E i) '' U i)) ∧
      (∀ i∈J,∀ x∈U i,∀ u : SpaceTimeModel,
        let e := extChartAt STModel (p i)
        let z := e (π x)
        let g := H.actualS1AuxiliaryWrittenMetric V (p i)
        let g₁ := coordTensor H.g (p i)
        chartB g z u u=1 → chartB g₁ z u u≤0 →
        chartB g₁ z u (writtenTime V (p i) z)≤0 →
        (1/2:ℝ)≤fderiv ℝ (τ∘(E i).symm∘e.symm) z u) ∧
      (∀ x∈AF,0<τ x)∧(∀ x∈AP,τ x<0) := by
  let C := B+1
  have BC : B<C := by dsimp [C]; linarith
  have D0 : 0≤B+C := add_nonneg B0 (B0.trans BC.le)
  let A := actualS1SeparatedNativeTemporalPathSystem π Q S Z PK PZ B B0 cap
  let h := WedgeEdge.temporalValue A (Subtype.val ⁻¹' F) C
  obtain ⟨hs,hB,hG,hF,hP⟩ := H.actualS1_same_native_temporal_path_value_in_the_separated_source
    V ε π Q F P Fo S Z PK PZ PT VS B C B0 BC cap sep
  have lf (x : Q) (X : x.val∈F) : C≤h x := by
    have H := hF x X
    change (C-B)/2≤h x-(C+B)/2 at H
    linarith only [H]
  have up (x : Q) (X : x.val∈P) : h x≤B := by
    have H := hP x X
    change h x-(C+B)/2≤-(C-B)/2 at H
    linarith only [H]
  obtain ⟨J,E,p,R,U,W,cov⟩ := H.actualS1_compact_source_produces_its_own_finite_native_borel_cover
    V O Oo KT VS π πc K Q Kc (fun x X=>QO (KQ X)) boxes
  obtain ⟨τ,sm,diff,F,P⟩ := H.actualS1_real_separated_smoothing_keeps_half_causal_margin_and_both_old_signs
    V ε ε0 O Oo KT VS π πc J E (fun i I=>(W i I).2.2.2.2) p R U
    (fun i I=>(W i I).1) (fun i I=>(W i I).2.1) (fun i I=>(W i I).2.2.1)
    Q (fun i I=>(W i I).2.2.2.1) QO h hs (B+C) D0 hB hG F P AF AP Fo Po Fc Pc FF PP B C BC lf up
  refine ⟨τ,J,E,p,U,cov,?_,sm,diff,?_,?_⟩
  · intro i I
    have room := subset_closure.trans (W i I).2.2.1
    exact ⟨(W i I).1,room.trans inter_subset_left,(W i I).2.2.2.2,
      fun x X=>(room X).2.1,(room.trans inter_subset_left).trans (W i I).2.2.2.1⟩
  · intro x X
    obtain ⟨i,I⟩ := mem_iUnion.mp (cov (KF X))
    obtain ⟨I',Y⟩ := mem_iUnion.mp I
    exact F i I' x ⟨Y,X⟩
  · intro x X
    obtain ⟨i,I⟩ := mem_iUnion.mp (cov (KP X))
    obtain ⟨I',Y⟩ := mem_iUnion.mp I
    exact P i I' x ⟨Y,X⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_compact_thickening_temporal_function_keeps_its_true_native_windows
