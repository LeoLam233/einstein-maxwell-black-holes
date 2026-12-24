import TOD6_OTHER_END_ACTUAL_FAR_PERSISTENT_CORNER_SIGNED_HESSIAN_WITH_ROWS_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_BLOCK_INV_SYMM_AND_METRIC_READ
import TOD6_OTHER_END_ACTUAL_WRITTEN_SCALE_ABS_AMBIENT_NORMAL
open Set Filter Function
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- In the actual chosen corner room, both literal signed rows have
positive normal scale. Their exact cut Hessians keep opposite signed
ambient coefficients, and every nearby label is on the same original side. -/
theorem OriginalKIDEndContext.other_end_actual_same_corner_both_positive_scales_and_native_hessians
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x → l.point ∈ Q.raw.HplusClosed → l.point ∈ Q.raw.HminusClosed →
      let h := Q.endMetric
      let I := fun y => (h y)⁻¹
      ∃ W A : Set M, ∃ f g : SpaceModel → ℝ, ∃ v w : SpaceModel, ∃ c d : ℝ,
        IsOpen W ∧ l.point ∈ W ∧ IsOpen A ∧ l.point ∈ closure A ∧ A ⊆ Q.raw.outside ∧
        l.germ = 𝓝[A] (Q.selectedEnd.ι x) ∧
        (∀ p ∈ W, A ∈ originalExteriorSideLabels Q.raw.outside p) ∧
        (∀ᶠ y in 𝓝 x, Q.selectedEnd.ι y ∈ A ↔ 0 < f y ∧ 0 < g y) ∧
        f x = 0 ∧ g x = 0 ∧ ContDiffAt ℝ ∞ f x ∧ ContDiffAt ℝ ∞ g x ∧
        0 < c ∧ 0 < d ∧ endMatrixPair (h x) v v = 1 ∧ endMatrixPair (h x) w w = 1 ∧
        (∀ u, fderiv ℝ f x u = c*endMatrixPair (h x) u v) ∧
        (∀ u, fderiv ℝ g x u = d*endMatrixPair (h x) u w) ∧
        otherEndWrittenConormalLength I f x = |c| ∧ otherEndWrittenConormalLength I g x = |-d| ∧
        (∀ u z, fderiv ℝ f x u = 0 → fderiv ℝ f x z = 0 →
          fderiv ℝ (fderiv ℝ f) x u z - fderiv ℝ f x (normCutIntrinsicGamma h x u z) =
            endMatrixPair (Q.endSecond x) u z * c) ∧
        (∀ u z, fderiv ℝ g x u = 0 → fderiv ℝ g x z = 0 →
          fderiv ℝ (fderiv ℝ g) x u z - fderiv ℝ g x (normCutIntrinsicGamma h x u z) =
            endMatrixPair (Q.endSecond x) u z * (-d)) := by
  obtain ⟨R,hR⟩ := Q.other_end_actual_persistent_far_corner_cut_signs_physical_Hessian_and_all_rows 1
    (Or.inl rfl)
  obtain ⟨R',hR',hB⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  refine ⟨max R R',hR'.trans (le_max_right _ _),?_⟩
  intro x hx l hX hP hM h I
  obtain ⟨W,A,f,g,v,w,c,d,_,_,hW,hlW,hA,hlA,hSub,hLabel,hPers,hf0,hg0,hf,hg,hSign,hc,hd,_,
    hDf,hDg,hv,hw,hHf,hHg,_,_,_,_,_,_⟩ := hR x ((le_max_left R R').trans_lt hx) l hX hP hM
  let p := Q.selectedEnd.ι x
  let J := mfderiv CutModel STModel Q.selectedEnd.ι x
  obtain ⟨_,hDet,_,hRead⟩ := hB x ((le_max_right R R').trans_lt hx)
  have hPhys (u z : SpaceModel) : endMatrixPair (h x) u z = Q.raw.g p (J u) (J z) :=
    (hRead u z).trans (Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric Q.selectedEnd x u z)
  have hfD (u : SpaceModel) : fderiv ℝ f x u = c*endMatrixPair (h x) u (-v) := by
    rw [hDf,hPhys,actualMetric_symmetry Q.raw.g Q.raw.lorentz]
  have hgD (u : SpaceModel) : fderiv ℝ g x u = d*endMatrixPair (h x) u w := by
    rw [hDg,hPhys,actualMetric_symmetry Q.raw.g Q.raw.lorentz]
  have hv' : endMatrixPair (h x) (-v) (-v) = 1 := by
    rw [hPhys]
    have hJ : J (-v) = -J v := map_neg (mfderiv CutModel STModel Q.selectedEnd.ι x) v
    simpa only [hJ,map_neg,neg_apply,neg_neg] using hv
  have hw' : endMatrixPair (h x) w w = 1 := (hPhys _ _).trans hw
  have hfScale := other_end_actual_written_scale_is_absolute_same_ambient_normal
    (h x) I f x (-v) c c hDet rfl hv' hfD rfl
  have hgScale := other_end_actual_written_scale_is_absolute_same_ambient_normal
    (h x) I g x w d (-d) hDet rfl hw' hgD (by rw [abs_neg])
  exact ⟨W,A,f,g,-v,w,c,d,hW,hX.symm ▸ hlW,hA,hX.symm ▸ hlA,hSub,hLabel,hPers,hSign,
    hf0,hg0,hf,hg,hc,hd,hv',hw',hfD,hgD,hfScale,hgScale,hHf,hHg⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_same_corner_both_positive_scales_and_native_hessians
