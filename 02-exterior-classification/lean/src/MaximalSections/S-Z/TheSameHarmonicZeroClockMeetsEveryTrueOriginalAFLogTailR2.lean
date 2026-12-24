import C30RTod5TheSelectedOriginalFarLabelsGiveTheirOwnOpenLogarithmicSphereAndClosedPhysicalTailsR3
import integration_tod3.RestActualOriginalPhysicalEndReceipt
import integration_tod3.RestActualOriginalHarmonicCofinality

namespace EMClassification.Tod4
open Set Filter Function
open Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- The harmonic zero section of the actual rest receipt is eventually
beyond every prescribed depth of the original radial chart. The event is
literally the old stationary product at time zero at the same physical
raw orbit label; neither the harmonic chart nor the exterior sphere is
rechosen for the stationary clock match. -/
theorem c30rTod5_each_deep_original_AF_log_tail_contains_the_literal_zero_time_harmonic_events_of_the_same_receipt
    (D : RestActualOriginalPhysicalEndReceipt H τ) (r : ℝ)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere))
    (source : e.source=H.actualTailQuotient '' {u:H.FarLabel | r<‖u.val‖})
    (read : ∀ u:H.FarLabel,r<‖u.val‖→(e (H.actualTailQuotient u)).1=Real.log ‖u.val‖)
    (d : ℝ) :
    ∃ R : ℝ,∀ y : SpaceModel,R<‖y‖→
      ∃ u : H.FarLabel,
        H.actualTailQuotient u∈e.source ∧
        d<(e (H.actualTailQuotient u)).1 ∧
        (D.product (0,H.actualTailQuotient u)).val=
          restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y) ∧
        (D.product.symm (D.product (0,H.actualTailQuotient u))).1=0 := by
  obtain ⟨R,r₀⟩ :=
    rest_mass_actual_same_harmonic_inverse_raw_label_cofinal D.a D.a0 D.m D.u
      (fun i=>(D.uC i).continuous) D.A D.right (max r (Real.exp d)) τ
  refine ⟨max D.productRadius R,?_⟩
  intro y Y
  let old : SpaceModel := (normOriginalTailFrame.symm ((normOriginalRestActualFourFrame D.a D.a0 D.m).symm
    (D.A.inverseChart (restTimeWrittenSlice τ y)))).2
  have U : max r (Real.exp d)<‖old‖ := r₀ y ((le_max_right _ _).trans_lt Y)
  have event := D.simultaneousCut y ((le_max_left _ _).trans_lt Y)
  let u : H.FarLabel := ⟨old,event.2.1⟩
  have R' : r<‖u.val‖ := (le_max_left _ _).trans_lt U
  have E' : Real.exp d<‖u.val‖ := (le_max_right _ _).trans_lt U
  have W : H.actualTailQuotient u∈e.source := by
    rw [source]
    exact ⟨u,R',rfl⟩
  have depth : d<(e (H.actualTailQuotient u)).1 := by
    rw [read u R']
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos d) E'
  exact ⟨u,W,depth,event.2.2.2 u rfl,congrArg Prod.fst (D.product.symm_apply_apply _)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_each_deep_original_AF_log_tail_contains_the_literal_zero_time_harmonic_events_of_the_same_receipt
