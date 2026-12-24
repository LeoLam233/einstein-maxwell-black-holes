import TOD6_HORIZON_ACTUAL_CORNER_LORENTZ_SPLIT_PHYSICAL_R3
import TOD6_HORIZON_ACTUAL_CORNER_INDEPENDENT_NULL_SCREEN_POSITIVE_R2
import TOD6_HORIZON_ACTUAL_AFFINE_LORENTZ_FRAME
import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_METRIC_RAISED_PAIR_INDEPENDENT
import TOD6_HORIZON_ACTUAL_CORNER_NORMALIZED_RAISED_FUTURE_NULL_R2

open Set Filter Function
open scoped Manifold RealInnerProductSpace
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

/-- The simultaneous kernel of two distinct normalized actual null
conormals is spacelike for the original physical metric. The Lorentz
frame is taken from that metric at the same original chart point. -/
theorem horizon_corner_original_metric_joint_null_kernel_positive
    (g : MetricField M) (hLor : LorentzSignature g) (p : M)
    (z : SpaceTimeModel) (hz : z ∈ (extChartAt STModel p).target)
    (time axis : SpaceTimeModel) (P Q : SpaceTimeModel →L[ℝ] ℝ)
    (htP : P time = 1) (htQ : Q time = 1) (hGap : P axis < Q axis)
    (hNullP : let G := coordTensor g p
      chartB G z (chartGradient G P z) (chartGradient G P z) = 0)
    (hNullQ : let G := coordTensor g p
      chartB G z (chartGradient G Q z) (chartGradient G Q z) = 0)
    (w : SpaceTimeModel) (hw : w ≠ 0) (hPw : P w = 0) (hQw : Q w = 0) :
    chartB (coordTensor g p) z w w > 0 := by
  let G := coordTensor g p
  let u := chartGradient G P z
  let v := chartGradient G Q z
  have hd : IsUnit (G z).det := isUnit_iff_ne_zero.mpr
    (actualWritten_lorentz_det_negative g hLor p hz).ne
  have hP (x : SpaceTimeModel) : chartB G z x u = P x := by
    rw [show u = chartGradient G P z from rfl,chartGradient_pair _ _ _ _ hd,P.hasFDerivAt.fderiv]
  have hQ (x : SpaceTimeModel) : chartB G z x v = Q x := by
    rw [show v = chartGradient G Q z from rfl,chartGradient_pair _ _ _ _ hd,Q.hasFDerivAt.fderiv]
  have hu : u ≠ 0 := by
    intro h
    have he := hP time
    rw [h,map_zero,htP] at he
    exact zero_ne_one he
  have hv : v ≠ 0 := by
    intro h
    have he := hQ time
    rw [h,map_zero,htQ] at he
    exact zero_ne_one he
  have hInd := horizon_corner_same_actual_metric_raised_pair_independent G z time axis hd P Q htP htQ hGap
  let I := ContinuousLinearEquiv.refl ℝ SpaceTimeModel
  have hz' : (0:SpaceTimeModel)+I z ∈ (extChartAt STModel p).target := by simpa [I] using hz
  obtain ⟨E,hE⟩ := horizon_actual_affine_written_Lorentz_frame g hLor p 0 z I hz'
  let J := fluxBoxFrame 1 (by norm_num)
  let A := E.trans J.symm
  have hRead (a b : SpaceTimeModel) : chartB G z a b = normWedgeSplitLorentzPair (A a) (A b) := by
    have h := hE a b
    rw [nullFluxBoxMetric_bilinear] at h
    simp only [I,ContinuousLinearEquiv.refl_apply,zero_add] at h
    change chartB G z a b = _ at h
    change chartB G z a b = chronologyFlatForm (E a) (E b) at h
    rw [h,←horizon_corner_flux_frame_split_flat_pair (A a) (A b)]
    change chronologyFlatForm (E a) (E b) = chronologyFlatForm (J (J.symm (E a))) (J (J.symm (E b)))
    rw [J.apply_symm_apply,J.apply_symm_apply]
  have hNZ (c : SpaceTimeModel) (hc : c ≠ 0) : A c ≠ 0 := fun hc0 =>
    hc (A.injective (hc0.trans (map_zero A).symm))
  have hSep (c : ℝ) : A v ≠ c • A u := fun he =>
    hInd c (A.injective (he.trans (map_smul A c u).symm))
  rw [hRead w w]
  exact horizon_corner_independent_null_common_screen (A u) (A v) (hNZ u hu) (hNZ v hv)
    ((hRead u u).symm.trans hNullP) ((hRead v v).symm.trans hNullQ) hSep (A w) (hNZ w hw)
    ((hRead u w).symm.trans ((chartB_symm g hLor p z _ _).trans ((hP w).trans hPw)))
    ((hRead v w).symm.trans ((chartB_symm g hLor p z _ _).trans ((hQ w).trans hQw)))

end
end EMClassification
#print axioms EMClassification.horizon_corner_original_metric_joint_null_kernel_positive
