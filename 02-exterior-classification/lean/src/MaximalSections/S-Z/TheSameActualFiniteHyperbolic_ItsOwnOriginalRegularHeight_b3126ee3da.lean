import C30RTod5TheSameActualPositiveOldCorotatingMeridianProducesItsRegularGraphItsOriginalEventAndTheLiteralSmallerPhysicalRadiusR2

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
theorem c30rTod5_the_same_actual_finite_hyperbolic_meridian_recovers_its_corotating_orbit_smoothness_from_the_real_spacetime_event_and_builds_its_regular_height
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
    (∀p∈D,ContMDiffAt NativeSpaceTimeModel STModel ∞ X (F p))→(∀p∈D,X (F p)=S (q p))→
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
  intro S C F D D₀ R ts height ss xs old metric sp time
  classical
  have op:IsOpen D:=isOpen_Ioo.prod Oo
  have fs:ContDiffOn ℝ ∞ F D:=
    C.symm.contDiff.comp_contDiffOn
      ((contDiff_fst.contDiffOn.mul (Real.contDiff_sinh.comp_contDiffOn ts)).prodMk
        ((contDiff_fst.contDiffOn.mul (Real.contDiff_cosh.comp_contDiffOn ts)).prodMk contDiff_snd.contDiffOn))
  have qs(p:P)(hp:p∈D):MDifferentiableAt I₃ CutModel q p:=by
    let Z:=X∘F
    let Y:P→H.actualOutsideOpen:=fun z=>if hz:Z z∈H.outside then ⟨Z z,hz⟩ else N.product (u (q p),q p)
    let Y₀:=fun z:P=>(Y z).val
    have inside:∀z∈D,Z z∈H.outside:=fun z hz=>by
      change X (F z)∈H.outside
      rw [old z hz]
      exact (N.product (u (q z),q z)).property
    have YZ:EqOn Y₀ Z D:=fun z hz=>by simp only [Y₀,Y,dif_pos (inside z hz)]
    have ms:ContMDiffAt I₃ NativeSpaceTimeModel ∞ F p:=
      contMDiffAt_iff_contDiffAt.mpr (fs.contDiffAt (op.mem_nhds hp))
    have sy:ContMDiffAt I₃ STModel ∞ Y p:=
      (ContMDiffAt.subtypeVal_comp_iff (I:=I₃) (I':=STModel) H.actualOutsideOpen Y p).mp
        (((xs p hp).comp p ms).congr_of_eventuallyEq ((op.eventually_mem hp).mono (fun z hz=>YZ hz)))
    let q₀:=Prod.snd∘N.product.symm∘Y
    have sq:ContMDiffAt I₃ CutModel ∞ q₀ p:=
      contMDiff_snd.contMDiffAt.comp p (N.productInverseSmooth.contMDiffAt.comp p sy)
    have eq:q=ᶠ[𝓝 p]q₀:=(op.eventually_mem hp).mono (fun z hz=>by
      have pz:Y z=N.product (u (q z),q z):=Subtype.ext ((YZ hz).trans (old z hz))
      change q z=(N.product.symm (Y z)).2
      rw [pz,N.product.symm_apply_apply])
    exact (sq.congr_of_eventuallyEq eq).mdifferentiableAt (by simp)
  exact c30rTod5_the_same_actual_positive_old_corotating_graph_produces_its_true_regular_regraph_and_the_same_physical_event_with_its_own_smaller_original_radius
    N u X G q O Oo δ b dp bp t ts height ss (fun p hp=>(xs p hp).mdifferentiableAt (by simp)) qs old metric sp time

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_finite_hyperbolic_meridian_recovers_its_corotating_orbit_smoothness_from_the_real_spacetime_event_and_builds_its_regular_height
