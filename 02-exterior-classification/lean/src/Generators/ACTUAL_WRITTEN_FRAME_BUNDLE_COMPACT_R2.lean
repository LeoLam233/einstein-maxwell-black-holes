import TOD6_HORIZON_GENERATOR_ACTUAL_NORMALIZED_FRAME_BUNDLE_COMPACT_R2
import TOD6_HORIZON_ACTUAL_AFFINE_LORENTZ_FRAME
import TOD6_HORIZON_LIGHT_SCREEN_FROM_WRITTEN_LORENTZ_R3
import TOD6_HORIZON_ACTUAL_AUXILIARY_OBSERVER_SMOOTH_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Every actual buffered written frame family is compact from the
original Lorentz metric and normalized covector, including its
possible limiting frames. -/
theorem ClassificationInput.original_horizon_written_frame_bundle_compact
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (K : Set SpaceTimeModel)
    (hK : IsCompact K) (hKO : K ⊆ (extChartAt STModel p).target)
    (k : SpaceTimeModel → SpaceTimeModel) (lam : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ)
    (hk : ContinuousOn k K) (hLam : ContinuousOn lam K)
    (hNull : ∀ z ∈ K, chartB (coordTensor H.g p) z (k z) (k z) = 0)
    (hOne : ∀ z ∈ K, lam z (k z) = 1)
    (hFuture : ∀ z ∈ K, chartB (coordTensor H.g p) z (k z)
      (writtenTime H.timeDirection p z) < 0) :
    IsCompact (horizonGeneratorOrthonormalFrameSet K
      (fun q => lam q.1 q.2) (fun q => chartB (coordTensor H.g p) q.1 (k q.1) q.2)
      (fun x u v => chartB (coordTensor H.g p) x u v)) := by
  let B := chartB (coordTensor H.g p)
  let k' := fun x : K => k x.val
  let P := fun x : K => lam x.val
  let B' := fun x : K => B x.val
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hB : Continuous B' := (continuousOn_iff_continuous_domRestrict.mp
    ((actualChartB_smooth H.g H.g_smooth p).continuousOn.mono hKO))
  have hk' : Continuous k' := continuousOn_iff_continuous_domRestrict.mp hk
  have hP : Continuous P := continuousOn_iff_continuous_domRestrict.mp hLam
  let W := horizonGeneratorOrthonormalFrameSet (univ : Set K)
    (fun q => P q.1 q.2) (fun q => B' q.1 (k' q.1) q.2) (fun x u v => B' x u v)
  have hW : IsCompact W := by
    apply horizon_generator_actual_normalized_frame_bundle_compact isCompact_univ B' k' P
      ((hP.comp continuous_fst).clm_apply continuous_snd)
      (((hB.comp continuous_fst).clm_apply (hk'.comp continuous_fst)).clm_apply continuous_snd)
      (((hB.comp continuous_fst).clm_apply continuous_snd.fst).clm_apply continuous_snd.snd)
    intro x _
    refine ⟨chartB_symm H.g H.lorentz p x.val,hNull _ x.property,
      hOne _ x.property,⟨writtenTime H.timeDirection p x.val,(hFuture _ x.property).ne⟩,?_⟩
    let J := ContinuousLinearEquiv.refl ℝ SpaceTimeModel
    have hx : 0 + J x.val ∈ (extChartAt STModel p).target := by
      simpa only [J,ContinuousLinearEquiv.refl_apply,zero_add] using hKO x.property
    obtain ⟨E,hE⟩ := horizon_actual_affine_written_Lorentz_frame H.g H.lorentz p 0 x.val J hx
    refine horizon_lightScreen_from_written_Lorentz_frame (B' x) E ?_ (k' x)
    intro u v
    have he := hE u v
    change chartB (nullFluxBoxMetric (coordTensor H.g p) 0 J) x.val u v = _ at he
    rw [nullFluxBoxMetric_bilinear] at he
    simpa only [J,ContinuousLinearEquiv.refl_apply,zero_add] using he
  let f := fun w : K × SpaceTimeModel × SpaceTimeModel => (w.1.val,w.2)
  have hTc : Continuous f := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hEq : f '' W = horizonGeneratorOrthonormalFrameSet K
      (fun q => lam q.1 q.2) (fun q => B q.1 (k q.1) q.2) (fun x u v => B x u v) := by
    ext q
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.1.property,hw.2⟩
    · intro hq
      exact ⟨(⟨q.1,hq.1⟩,q.2),⟨mem_univ _,hq.2⟩,rfl⟩
  rw [← hEq]
  exact hW.image hTc

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_horizon_written_frame_bundle_compact