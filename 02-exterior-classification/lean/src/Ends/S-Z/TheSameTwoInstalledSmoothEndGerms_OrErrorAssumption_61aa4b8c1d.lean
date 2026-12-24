import C30RSeatEndsTheTrueExtremeCanonicalPhysicalSwitchGetsTheNeededWholeMetricFirstJetOnItsOwnCoframeDirectlyFromTheActualFourDimensionalCorotatingFieldR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ClassificationInput Tod4 WedgeEdge Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)
local notation "Key" => (Ix4×Ix4×Option Ix4)

variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]

theorem the_same_physical_raw_and_cap_germs_on_an_actual_sharp_extreme_annulus_receive_a_uniform_genuine_first_jet_of_their_installed_tensors_directly_from_the_jointly_smooth_field_words
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)
 {j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)(Γ:C→ℝ)
 (horizon:C→ℝ×(ℝ×ℝ))(P:ℝ→C→C)(up:Bool)(Φ:C×ℝ→C)(i:C)(K:Set (ℝ×Ω))
 (δ:ℝ)(δp:0<δ):
 let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let raw:=fun (e s:ℝ)=>restMassActualNativeSpacetimeTensorPull (X e) (c30rGlobalSharpTensor Q s)
 let model:=fun s=>originalSharpExtremePhysicalLimit A Γ horizon P up i s
 (∀a b:Ix4,∀I:List Ix4,∃L≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
     |gncActualOrdinaryWord I (fun y=>raw ε s y a b) z-gncActualOrdinaryWord I (fun y=>model s y a b) z|≤L*ε ∧
     ContDiffAt ℝ ∞ (fun y=>raw ε s y a b) z ∧ ContDiffAt ℝ ∞ (fun y=>model s y a b) z)→
 ∃V≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,∀ (G M:Cov2),
    G=ᶠ[𝓝 z]raw ε s→ M=ᶠ[𝓝 z]model s→
    ContDiffAt ℝ ∞ G z ∧ ContDiffAt ℝ ∞ M z ∧
    ‖G z-M z‖≤V*ε ∧ ∀b:Ix4,‖fderiv ℝ G z (eAxis b)-fderiv ℝ M z (eAxis b)‖≤V*ε:=by
  intro π X raw model joint
  have words(a b:Ix4)(I:List Ix4):∃L≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
       |gncActualOrdinaryWord I (fun y=>raw ε s y a b) z-gncActualOrdinaryWord I (fun y=>model s y a b) z|≤L*ε:=by
    obtain ⟨L,Lp,ok⟩:=joint a b I
    exact ⟨L,Lp,fun ε he s hs z hz=>(ok ε he s hs z hz).1⟩
  obtain ⟨V,vp,old⟩:=the_fixed_physical_extreme_end_supplies_both_true_metric_inputs_of_the_installed_switch_to_first_order_from_its_original_corotating_field_words Q A Γ horizon P up Φ i K δ δp words
  refine ⟨V,vp,?_⟩
  intro ε he s hs z hz G M ge me
  have point(a b:Ix4):ContDiffAt ℝ ∞ (fun y=>raw ε s y a b) z ∧ ContDiffAt ℝ ∞ (fun y=>model s y a b) z:=by
    obtain ⟨_,_,ok⟩:=joint a b []
    exact (ok ε he s hs z hz).2
  have gr:ContDiffAt ℝ ∞ (raw ε s) z:=contDiffAt_pi.mpr (fun a=>contDiffAt_pi.mpr (fun b=>(point a b).1))
  have mr:ContDiffAt ℝ ∞ (model s) z:=contDiffAt_pi.mpr (fun a=>contDiffAt_pi.mpr (fun b=>(point a b).2))
  have dg:ContDiffAt ℝ ∞ G z:=gr.congr_of_eventuallyEq ge
  have dm:ContDiffAt ℝ ∞ M z:=mr.congr_of_eventuallyEq me
  exact ⟨dg,dm,old ε he s hs z hz G M ge me (dg.differentiableAt (by simp)) (dm.differentiableAt (by simp))⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_physical_raw_and_cap_germs_on_an_actual_sharp_extreme_annulus_receive_a_uniform_genuine_first_jet_of_their_installed_tensors_directly_from_the_jointly_smooth_field_words
