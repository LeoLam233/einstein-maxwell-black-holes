import TOD6_OTHER_END_ACTUAL_FAR_CORNER_SIGNED_CUT_WITH_ALL_NATIVE_ROWS_R6
import TOD6_OTHER_END_ACTUAL_SAME_CUT_TWO_SIGNED_PRESSURES_COMPATIBLE_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_BLOCK_INV_SYMM_AND_METRIC_READ

open Set Filter Function Matrix
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- On every sufficiently far actual selected original corner germ
the exact two written inequalities have the same normalized inward
pressure for each of L and its oriented dual. -/
theorem OriginalKIDEndContext.other_end_actual_far_corner_produces_same_cut_compatible_pressures
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (hS : s=1 ∨ s= -1) :
    ∃ R : ℝ, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x → l.point ∈ Q.raw.HplusClosed → l.point ∈ Q.raw.HminusClosed →
      let p := Q.selectedEnd.ι x
      let J := mfderiv CutModel STModel Q.selectedEnd.ι x
      let I := fun y => (Q.endMetric y)⁻¹
      ∃ side : Set M, ∃ f g : SpaceModel → ℝ, ∃ v w : SpaceModel, ∃ c d : ℝ,
        IsOpen side ∧ p ∈ closure side ∧ side ⊆ Q.raw.outside ∧ l.germ = 𝓝[side] p ∧
        f x = 0 ∧ g x = 0 ∧ ContDiffAt ℝ ∞ f x ∧ ContDiffAt ℝ ∞ g x ∧
        (∀ᶠ y in 𝓝 x, Q.selectedEnd.ι y ∈ side ↔ 0 < f y ∧ 0 < g y) ∧
        0 < c ∧ 0 < d ∧ v ≠ w ∧
        (∀ u : SpaceModel, fderiv ℝ f x u = c * Q.raw.g p (J (-v)) (J u)) ∧
        (∀ u : SpaceModel, fderiv ℝ g x u = d * Q.raw.g p (J w) (J u)) ∧
        Q.raw.g p (J v) (J v) = 1 ∧ Q.raw.g p (J w) (J w) = 1 ∧
        (∀ dual : Bool, otherEndWrittenInwardPairing I f (Q.otherEndNativeRealRaisedField s dual) x =
          otherEndWrittenInwardPairing I g (Q.otherEndNativeRealRaisedField s dual) x) := by
  obtain ⟨R₁,hR⟩ := Q.other_end_actual_same_far_corner_cut_signs_and_all_native_rows s hS
  obtain ⟨R₂,_,hG⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  refine ⟨max R₁ R₂,?_⟩
  intro x hx l hX hP hM p J I
  obtain ⟨side,f,g,v,w,c,d,a,b,hO,hC,hSub,hSide,hf,hg,hCf,hCg,hSign,hc,hd,hvw,hdf,hdg,
    hv,hw,h1,h2,h3,h4,_,_⟩ := hR x ((le_max_left _ _).trans_lt hx) l hX hP hM
  obtain ⟨hBlock,hDet,hSym,hMetric⟩ := hG x ((le_max_right _ _).trans_lt hx)
  have hvM : endMatrixPair (Q.endMetric x) v v = 1 := by
    rw [hMetric,Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric]
    exact hv
  have hvN : endMatrixPair (Q.endMetric x) (-v) (-v) = 1 := by
    calc
      endMatrixPair (Q.endMetric x) (-v) (-v) =
          endMatrixPair (Q.endMetric x) v v := by
        rw [hMetric,hMetric]
        let B := Q.raw.otherEndActualCutBilinear Q.selectedEnd x
        change B (-v) (-v) = B v v
        calc
          B (-v) (-v) = (-B v) (-v) := congrArg (fun F : SpaceModel →ₗ[ℝ] ℝ => F (-v)) (map_neg B v)
          _ = -(B v (-v)) := rfl
          _ = B v v := by rw [map_neg,neg_neg]
      _ = 1 := hvM
  have hw' : endMatrixPair (Q.endMetric x) w w = 1 := by
    rw [hMetric,Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric]
    exact hw
  have hf' (u : SpaceModel) : fderiv ℝ f x u = c * endMatrixPair (Q.endMetric x) u (-v) := by
    rw [hMetric,Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric,hdf]
    exact congrArg (fun r : ℝ => c*r) (actualMetric_symmetry Q.raw.g Q.raw.lorentz p _ _)
  have hg' (u : SpaceModel) : fderiv ℝ g x u = d * endMatrixPair (Q.endMetric x) u w := by
    rw [hMetric,Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric,hdg]
    exact congrArg (fun r : ℝ => d*r) (actualMetric_symmetry Q.raw.g Q.raw.lorentz p _ _)
  have hComp := Q.other_end_actual_same_cut_signed_pair_pressure_compatibility x v w f g s a b c d
    hc hd hDet hSym hBlock hvN hw' hf' hg' h1 h2 h3 h4
  exact ⟨side,f,g,v,w,c,d,hO,hC,hSub,hSide,hf,hg,hCf,hCg,hSign,hc,hd,hvw,hdf,hdg,hv,hw,hComp⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_far_corner_produces_same_cut_compatible_pressures