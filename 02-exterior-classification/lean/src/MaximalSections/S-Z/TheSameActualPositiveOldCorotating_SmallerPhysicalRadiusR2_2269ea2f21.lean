import C30RTod5TheOriginalPositiveFiniteSectionItselfBuildsItsOwnRegularRadiusInverseAndHeightInTheSameSignedPhysicalMetricR2
import C30RTod5TheSamePositiveRegularFiniteMeridianKeepsItsOriginalUncutSectionEventThroughItsActualPhysicalRadiusInverseR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric TopologicalSpace C30RSeatEnds ClassificationInput
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×Ω)
local notation "I₃" => 𝓘(ℝ,P)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- Regraph the same original physical old meridian in the positive
regular radius. The regular height and its inverse radius are not
another solution: the actual spacetime event still lies on the same
global stationary old section with the original moving label. The
positive radius which centers its physical zoom never exceeds the
regular radius of that very event. -/
theorem c30rTod5_the_same_actual_positive_old_corotating_graph_produces_its_true_regular_regraph_and_the_same_physical_event_with_its_own_smaller_original_radius
    (N:RestActualOriginalPhysicalEndReceipt H τ)(u:Q→ℝ)(X:E→M)(G:Cov2)(q:P→Q)
    (O:Set Ω)(Oo:IsOpen O)(δ b:ℝ)(dp:0<δ)(bp:0≤b)(t:P→ℝ):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let S:=fun q:Q=>(N.product (u q,q)).val
    let C:=c30rTod5CanonicalTravelSlots
    let F:=fun p:P=>C.symm (p.1*Real.sinh (t p),p.1*Real.cosh (t p),p.2)
    let D:=Ioo (0:ℝ) δ×ˢO
    let D₀:=Ioo (0:ℝ) (δ/2)×ˢO
    let R:=c30rTod5ActualRegularOldFiniteSpatialSlots
    ContDiffOn ℝ ∞ t D→(∀p∈D,|t p|≤b)→ContMDiff CutModel STModel ∞ S→
    (∀p∈D,MDifferentiableAt NativeSpaceTimeModel STModel X (F p))→
    (∀p∈D,MDifferentiableAt I₃ CutModel q p)→(∀p∈D,X (F p)=S (q p))→
    (∀p∈D,G (F p)=restMassActualNativeSpacetimeTensorPull X H.g (F p))→
    (∀p∈D,∀a:TangentSpace CutModel (q p),let w:=mfderiv CutModel STModel S (q p) a;0≤H.g (S (q p)) w w)→
    (∀p∈D,chartB G (F p) (C.symm (1,0,0)) (C.symm (1,0,0))<0)→
    ∃ρ w:P→ℝ,ContDiffOn ℝ ∞ ρ D₀ ∧ ContDiffOn ℝ ∞ w D₀ ∧
      (∀p∈D₀,(ρ p,p.2)∈D ∧ ρ p*Real.cosh (t (ρ p,p.2))=p.1 ∧
        w p=ρ p*Real.sinh (t (ρ p,p.2)) ∧ |w p|≤(1-Real.exp (-2*b))*p.1 ∧
        ρ p≤p.1 ∧ (∀r∈Ioo (0:ℝ) δ, (r * Real.cosh (t (r,p.2)) = p.1) → r = ρ p)) ∧
      let v:=w∘R
      let j:=actualGraphTiltedRepackImmersion v
      let q₀:=fun x:V=>let p:=R x;q (ρ p,p.2)
      ContDiffOn ℝ ∞ v (R ⁻¹' D₀) ∧ ∀x∈R ⁻¹' D₀,X (j x)=S (q₀ x):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro S C F D D₀ R ts height ss xs qs old metric sp time
  obtain ⟨ρ,w,ρs,ws,inv,mon⟩:=
    c30rTod5_the_true_old_finite_section_itself_produces_the_physical_regular_meridian_inverse_before_reflection
      X G S q O Oo δ b dp bp t ts height xs qs (fun p _=>(ss _).mdifferentiableAt (by simp)) old metric sp time
  refine ⟨ρ,w,ρs,ws,?_,?_,?_⟩
  · intro p pp
    have h:=inv p pp
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_,h.2.2.2.2⟩
    rw [←h.2.1]
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left (Real.one_le_cosh (t (ρ p,p.2))) h.1.1.1.le)
  · exact ws.comp R.contDiff.contDiffOn (fun _ k=>k)
  · exact c30rTod5_the_same_regular_meridians_actual_radius_inverse_keeps_the_original_graph_event_in_every_true_positive_receiver
      N X q u t ρ w O δ old (fun p pp=>let a:=inv p pp;⟨a.1,a.2.1,a.2.2.1⟩)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_positive_old_corotating_graph_produces_its_true_regular_regraph_and_the_same_physical_event_with_its_own_smaller_original_radius
