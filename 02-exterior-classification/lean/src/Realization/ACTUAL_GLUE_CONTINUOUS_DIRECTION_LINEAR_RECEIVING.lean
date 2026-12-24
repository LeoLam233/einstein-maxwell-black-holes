import TOD2_REALIZATION_ACTUAL_GLUE_CONTINUOUS_NATIVE_DIRECTION_R4
import TOD2_REALIZATION_ACTUAL_GLUE_PUBLISHED_INCLUSIONS_TRUE_DIFFERENTIAL

/-! Linear receiving charts preserve the real glued future direction. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
local notation "E" => SpaceTimeModel

variable {K X I:Type*} {C:I→Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace X] [ChartedSpace K X] [∀i,TopologicalSpace (C i)] [∀i,ChartedSpace K (C i)]
  [IsManifold (modelWithCornersSelf ℝ K) ∞ X] [∀i,IsManifold (modelWithCornersSelf ℝ K) ∞ (C i)]

theorem original_actual_glued_direction_is_continuous_after_one_global_linear_receiving
    (L:K≃L[ℝ]E) (e:∀i,OpenPartialHomeomorph (C i) X)
    (smooth:let _ : ChartedSpace K (Space e):=originalGluedChartedSpace e
      IsManifold (modelWithCornersSelf ℝ K) ∞ (Space e)) :
    let _ : ChartedSpace K (Space e):=originalGluedChartedSpace e
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace L
    let _ : ∀i,ChartedSpace E (C i):=fun _=>actualLinearReceivingChartedSpace L
    let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace L
    ∀(Jx:X→E≃L[ℝ]E) (Jc:∀i,C i→E≃L[ℝ]E)
      (Vx:(x:X)→TVec x) (Vc:∀i,(c:C i)→TVec c),
      (∀x,(Jx x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)→
      (∀i c,(Jc i c).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) c)→
      (∀i c,c∈(e i).source→∀u,Jc i c u=Jx (e i c) (mfderiv STModel STModel (e i) c u))→
      (∀i c,c∈(e i).source→mfderiv STModel STModel (e i) c (Vc i c)=Vx (e i c))→
      ContinuousDirection Vx→(∀i,ContinuousDirection (Vc i))→
      ContinuousDirection (originalGluedContravariantOne e Jx Jc Vx Vc) := by
  let _ : ChartedSpace K (Space e):=originalGluedChartedSpace e
  let _ : IsManifold (modelWithCornersSelf ℝ K) ∞ (Space e):=smooth
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace L
  let _ : ∀i,ChartedSpace E (C i):=fun _=>actualLinearReceivingChartedSpace L
  let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace L
  let _ : IsManifold STModel ∞ X:=actual_linear_receiving_atlas_has_same_smooth_transition L
  let _ : ∀i,IsManifold STModel ∞ (C i):=fun _=>actual_linear_receiving_atlas_has_same_smooth_transition L
  let _ : IsManifold STModel ∞ (Space e):=actual_linear_receiving_atlas_has_same_smooth_transition L
  change ∀(Jx:X→E≃L[ℝ]E) (Jc:∀i,C i→E≃L[ℝ]E),_
  intro Jx Jc Vx Vc Dx Dc coc overlap Cx Cc
  obtain ⟨Xv,Cv⟩:=original_glued_contravariant_one_reads_exactly_both_physical_pieces
    e Jx Jc (fun i x=>mfderiv STModel STModel (e i) x) Vx Vc coc overlap
  rintro (x|⟨i,⟨x,h⟩⟩)
  · have df (y:X) : MDifferentiableAt STModel STModel (exteriorIncl e) y :=
      (original_installed_actual_smooth_inclusion_and_local_inverse («E» := E) (exteriorIncl e)
        (original_exterior_openEmbedding e) y (original_installed_open_chart_keeps_exact_linear_receiving_member L _ _ y (Or.inl ⟨y,rfl⟩))).1.mdifferentiableAt (by simp)
    have R : chartAt E (exteriorIncl e x)=installedOpenChart (exteriorIncl e)
        (original_exterior_openEmbedding e) x := by
      change (exteriorInstalledChart e x).trans L.toHomeomorph.toOpenPartialHomeomorph=_
      exact OpenPartialHomeomorph.trans_assoc _ _ _
    exact original_installed_continuous_direction_uses_exact_native_forward_rows (exteriorIncl e)
      (original_exterior_openEmbedding e) x (exteriorIncl e x) R Jx Dx df Vx _ Xv Cx
  · have df (y:C i) : MDifferentiableAt STModel STModel (collarIncl e i) y :=
      (original_installed_actual_smooth_inclusion_and_local_inverse («E» := E) (collarIncl e i)
        (original_collar_openEmbedding e i) y (original_installed_open_chart_keeps_exact_linear_receiving_member L _ _ y (Or.inr ⟨⟨i,y⟩,rfl⟩))).1.mdifferentiableAt (by simp)
    let p:Space e:=Sum.inr ⟨i,⟨x,h⟩⟩
    have R : chartAt E p=installedOpenChart (collarIncl e i) (original_collar_openEmbedding e i) x := by
      change (collarInstalledChart e i x).trans L.toHomeomorph.toOpenPartialHomeomorph=_
      exact OpenPartialHomeomorph.trans_assoc _ _ _
    exact original_installed_continuous_direction_uses_exact_native_forward_rows (collarIncl e i)
      (original_collar_openEmbedding e i) x p R (Jc i) (Dc i) df (Vc i) _ (Cv i) (Cc i)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_glued_direction_is_continuous_after_one_global_linear_receiving
