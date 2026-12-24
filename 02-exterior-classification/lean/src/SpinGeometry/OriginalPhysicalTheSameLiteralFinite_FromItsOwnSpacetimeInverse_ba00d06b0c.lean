import C30RTod5TheSameActualOldFiniteGraphEventAutomaticallyMakesItsOwnPositiveOrbitReaderSmoothBeforeTransferringTheJacobiTrace

/-! A positive finite chart writes the actual old or final section.
Its orbit reading is known to be smooth from the actual product.
The other direction uses the physical inverse of the same spacetime
writer and its literal three spatial coordinates, not an independent
smooth structure on the same angular labels. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => C30RBase H

theorem the_same_actual_finite_graph_recut_uses_its_literal_spacetime_inverse_to_pay_both_smooth_orbit_chart_directions
    (N : RestActualOriginalPhysicalEndReceipt H τ) (u : Q→ℝ)
    (e : OpenPartialHomeomorph Q SpaceModel)
    (X : OpenPartialHomeomorph SpaceTimeModel M) (w : SpaceModel→ℝ) :
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
    let j := actualGraphTiltedRepackImmersion w
    let σ : Q→M := fun q=>(N.product (u q,q)).val
    ContDiffOn ℝ ∞ w e.target →
    ContMDiffOn NativeSpaceTimeModel STModel ∞ X X.source →
    ContMDiffOn STModel NativeSpaceTimeModel ∞ X.symm X.target →
    MapsTo j e.target X.source →
    (∀z∈e.target,X (j z)=σ (e.symm z)) →
    ContMDiff CutModel STModel ∞ σ →
    let writer := fun q=>(actualAxisRepack (X.symm (σ q))).2
    EqOn e writer e.source ∧ ContMDiffOn CutModel CutModel ∞ e e.source ∧
      ContMDiffOn CutModel CutModel ∞ e.symm e.target := by
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro j σ ws Xs Xb jSrc read ss writer
  have physical (q:Q) (hq:q∈e.source) : X (j (e q))=σ q := by
    have eq := read (e q) (e.map_source hq)
    rwa [e.left_inv hq] at eq
  have point (q:Q) (hq:q∈e.source) : σ q∈X.target :=
    (physical q hq) ▸ X.map_source (jSrc (e.map_source hq))
  have write : EqOn e writer e.source := by
    intro q hq
    change e q=(actualAxisRepack (X.symm (σ q))).2
    rw [←physical q hq,X.left_inv (jSrc (e.map_source hq))]
    change e q=(actualAxisRepack (actualAxisRepack.symm (w (e q),e q))).2
    rw [ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨write,?_,?_⟩
  · have linear : ContMDiff NativeSpaceTimeModel CutModel ∞
        (fun z:SpaceTimeModel=>(actualAxisRepack z).2) :=
      contMDiff_iff_contDiff.mpr (contDiff_snd.comp actualAxisRepack.contDiff)
    have bs : ContMDiffOn CutModel NativeSpaceTimeModel ∞ (X.symm ∘ σ) e.source :=
      Xb.comp ss.contMDiffOn point
    have s : ContMDiffOn CutModel CutModel ∞ writer e.source := linear.comp_contMDiffOn bs
    exact s.congr write
  · intro x hx
    exact (c30rTod5_the_same_literal_positive_old_graph_event_recovers_its_smooth_original_orbit_read_from_its_own_product_inverse
      N u X w e.symm e.target e.open_target x hx ws
      ((Xs (j x) (jSrc hx)).contMDiffAt (X.open_source.mem_nhds (jSrc hx))) read).contMDiffWithinAt

#print axioms the_same_actual_finite_graph_recut_uses_its_literal_spacetime_inverse_to_pay_both_smooth_orbit_chart_directions
end
end EMClassification.Tod4
