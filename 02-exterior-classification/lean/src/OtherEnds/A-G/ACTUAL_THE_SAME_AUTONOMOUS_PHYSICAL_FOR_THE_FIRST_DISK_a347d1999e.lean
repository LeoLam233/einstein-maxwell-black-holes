import TOD6_OTHER_END_ACTUAL_THE_REAL_OBSERVER_NORMALIZED_SPACETIME_ORBIT_AND_TWO_ACTUAL_SCREEN_VECTORS_FOLLOW_ONE_SMOOTH_NATIVE_TANGENT_FRAME_EQUATION_READING_KAPPA_FROM_THE_SAME_PHYSICAL_DUAL
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_original_marked_frame_ode_pays_the_screen_jacobi_initial_clock_and_radical_data
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (L:(b:M)→TVec b) (E:Fin 2→ℝ→SpaceTimeModel)
    (lam:(b:M)→TVec b→L[ℝ]ℝ) (p:M) (s:ℝ)
    (hD:let Z:=writtenOriginalMarkedFrame γ L E p
      HasDerivAt Z (originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p) (Z s)) s) :
    let e:=extChartAt STModel p
    let v:=chartForward p (γ s) (L (γ s))
    let u:=fun t:ℝ => chartForward p (γ t) (E 0 t)
    let w:=fun t:ℝ => chartForward p (γ t) (E 1 t)
    let A:=chartGamma (coordTensor H.g p) (e (γ s)) v
    HasDerivAt (fun t:ℝ => e (γ t)) v s ∧
    ∃ d₁ d₂:SpaceTimeModel,∃ c₁ c₂:ℝ,HasDerivAt u d₁ s ∧ HasDerivAt w d₂ s ∧
      d₁+A (u s)=c₁ • v ∧ d₂+A (w s)=c₂ • v := by
  dsimp only
  let Z:=writtenOriginalMarkedFrame γ L E p
  let G:=coordTensor H.g p
  let Q:=horizonFrameWrittenCovector lam p
  let q:=Z s
  let d:=originalMarkedFrameField G Q q
  let f:=ContinuousLinearMap.fst ℝ GeodesicState (SpaceTimeModel×SpaceTimeModel)
  let g:=ContinuousLinearMap.snd ℝ GeodesicState (SpaceTimeModel×SpaceTimeModel)
  let u:=ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel
  let w:=ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel
  have hZ:HasDerivAt Z d s:=hD
  refine ⟨(u.comp f).hasFDerivAt.comp_hasDerivAt s hZ,d.2.1,d.2.2,
    -(horizonGeneratorCovectorDerivative G Q q.1.1 q.1.2 q.2.1),
    -(horizonGeneratorCovectorDerivative G Q q.1.1 q.1.2 q.2.2),
    (u.comp g).hasFDerivAt.comp_hasDerivAt s hZ,(w.comp g).hasFDerivAt.comp_hasDerivAt s hZ,?_,?_⟩
  · exact sub_add_cancel _ _
  · exact sub_add_cancel _ _

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_marked_frame_ode_pays_the_screen_jacobi_initial_clock_and_radical_data
