import TOD6_HORIZON_GENERATOR_ACTUAL_WRITTEN_FRAME_BUNDLE_COMPACT_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_INITIAL_NORMALIZED_SCREEN_FRAME_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The base of this bundle is the marked phase. Its projection into
spacetime can repeat; no global choice of a screen frame is required. -/
theorem ClassificationInput.other_end_actual_entire_screen_frame_fiber_over_a_compact_marked_phase_chart_is_compact
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    (p:M) (b:P→M) (hb:Continuous b) (hp:∀ y,b y∈(extChartAt STModel p).source)
    (k W:(y:P)→TVec (b y))
    (hk:Continuous (fun y:P => chartForward p (b y) (k y)))
    (hW:Continuous (fun y:P => chartForward p (b y) (W y)))
    (hNull:∀ y,H.g (b y) (k y) (k y)=0) (hPair:∀ y,H.g (b y) (W y) (k y)≠0) :
    let e:=extChartAt STModel p
    let B:=fun y:P => chartB (coordTensor H.g p) (e (b y))
    let z:=fun y:P => chartForward p (b y) (k y)
    let w:=fun y:P => chartForward p (b y) (W y)
    let lam:=fun y:P => (B y (w y) (z y))⁻¹ • B y (w y)
    let F:=horizonGeneratorOrthonormalFrameSet (univ:Set P) (fun q => lam q.1 q.2)
      (fun q => B q.1 (z q.1) q.2) (fun y u v => B y u v)
    IsCompact F ∧ ∀ y:P,∃ u v:SpaceTimeModel,(y,u,v)∈F := by
  dsimp only
  let e:=extChartAt STModel p
  let B:=fun y:P => chartB (coordTensor H.g p) (e (b y))
  let z:=fun y:P => chartForward p (b y) (k y)
  let w:=fun y:P => chartForward p (b y) (W y)
  let B₁:=fun y:P => B y (w y)
  let D:=fun y:P => B₁ y (z y)
  let lam:=fun y:P => (D y)⁻¹ • B₁ y
  have hChart : Continuous (fun y:P => e (b y)) := by
    exact continuous_iff_continuousAt.mpr (fun y => ((continuousOn_extChartAt p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds (hp y))).comp (f:=b) hb.continuousAt)
  have hB : Continuous B := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact ((actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds
      (e.map_source (hp y)))).continuousAt.comp (f:=fun t:P => e (b t)) hChart.continuousAt
  have hPhys (y:P) (u v:TVec (b y)) : B y (chartForward p (b y) u) (chartForward p (b y) v)=H.g (b y) u v := by
    change chartB (coordTensor H.g p) (e (b y)) _ _=_
    rw [chartB_read_at_source H.g p (b y) (hp y),chartBackward_forward p (b y) (hp y) u,
      chartBackward_forward p (b y) (hp y) v]
  have hz (y:P) : B y (z y) (z y)=0 := (hPhys y _ _).trans (hNull y)
  have hD (y:P) : D y≠0 := (hPhys y _ _).trans_ne (hPair y)
  have hOne (y:P) : lam y (z y)=1 := by
    change (D y)⁻¹*D y=1
    exact inv_mul_cancel₀ (hD y)
  have hBC : Continuous B₁ := hB.clm_apply hW
  have hDC : Continuous D := hBC.clm_apply hk
  have hLam : Continuous lam := (hDC.inv₀ hD).smul hBC
  have hSym (y:P) : ∀ u v,B y u v=B y v u := chartB_symm H.g H.lorentz p _
  have hLs (y:P) : ∃ U V,LightScreen (B y) (z y) U V := by
    let J:=ContinuousLinearEquiv.refl ℝ SpaceTimeModel
    have ht : 0+J (e (b y))∈e.target := by simpa only [J,ContinuousLinearEquiv.refl_apply,zero_add] using e.map_source (hp y)
    obtain ⟨E,hE⟩:=horizon_actual_affine_written_Lorentz_frame H.g H.lorentz p 0 (e (b y)) J ht
    refine horizon_lightScreen_from_written_Lorentz_frame (B y) E ?_ (z y)
    intro a d
    have he:=hE a d
    change chartB (nullFluxBoxMetric (coordTensor H.g p) 0 J) (e (b y)) a d=_ at he
    rw [nullFluxBoxMetric_bilinear] at he
    simpa only [B,J,ContinuousLinearEquiv.refl_apply,zero_add] using he
  constructor
  · apply horizon_generator_actual_normalized_frame_bundle_compact isCompact_univ B z lam
      ((hLam.comp continuous_fst).clm_apply continuous_snd)
      (((hB.comp continuous_fst).clm_apply (hk.comp continuous_fst)).clm_apply continuous_snd)
      (((hB.comp continuous_fst).clm_apply continuous_snd.fst).clm_apply continuous_snd.snd)
    intro y _
    exact ⟨hSym y,hz y,hOne y,⟨w y,(hSym y _ _).trans_ne (hD y)⟩,hLs y⟩
  · intro y
    obtain ⟨U,V,h⟩:=hLs y
    obtain ⟨E,hE,hGram⟩:=horizon_lightScreen_normalized_covector_initial_frame (B y) (z y) U V h (hSym y) (hz y) (lam y) (hOne y)
    refine ⟨E 0,E 1,mem_univ _,(hE 0).1,(hE 1).1,(hE 0).2,(hE 1).2,?_,?_,?_⟩
    · change B y (E 0) (E 0)=1
      simpa using hGram 0 0
    · change B y (E 1) (E 1)=1
      simpa using hGram 1 1
    · change B y (E 0) (E 1)=0
      simpa using hGram 0 1

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_entire_screen_frame_fiber_over_a_compact_marked_phase_chart_is_compact
