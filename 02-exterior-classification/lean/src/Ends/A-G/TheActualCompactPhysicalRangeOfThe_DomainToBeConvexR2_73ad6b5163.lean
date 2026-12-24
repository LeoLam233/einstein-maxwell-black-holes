import C30RSeatEndsEverySmoothOriginalDeformationOfTheSameFinitePhysicalFieldsPreservesTheLinearErrorOfAllItsNativeFourDimensionalJetsUniformlyInTheTrueCompactParameterRangeR2
import Mathlib.Geometry.Manifold.PartitionOfUnity
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Matrix Manifold
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RC" => (ModelWithCorners.prod RModel PC)
local notation "RRC" => (ModelWithCorners.prod RModel RC)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]



private theorem actualNativeAnnularJetFromGerm (f g:E→ℝ)(I:List Ix4)(z:E)(eq:f=ᶠ[𝓝 z]g):
 gncActualOrdinaryWord I f z=gncActualOrdinaryWord I g z:=by
 obtain ⟨O,sub,oo,mem⟩:=mem_nhds_iff.mp (show {x|f x=g x}∈𝓝 z from eq)
 exact actualNH_native_word_agrees_on_the_same_open_room O oo I f g (fun _ h=>sub h) mem

/-- One set of genuine values, not their possibly singular convex hull,
suffices. The cutoff is identically one on a neighbourhood of the actual
values, so not one derivative of the physical deformation is changed. -/
theorem the_native_four_dimensional_end_jets_of_a_parameterized_deformation_only_need_its_compact_actual_value_range_inside_the_true_nonsingular_room
 {P X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X]
 (S:Set E)(step:P→ℝ)(en:∀p,0≤step p)(O:P→Set E)(oo:∀p,IsOpen (O p))(live:∀p,S⊆O p)
 (U K:Set X)(uo:IsOpen U)(kc:IsCompact K)(ku:K⊆U)(F:X→ℝ)(Fs:ContDiffOn ℝ ∞ F U)
 (f h:P→E→X)(fs:∀p,ContDiffOn ℝ ∞ (f p) (O p))(hs:∀p,ContDiffOn ℝ ∞ (h p) (O p))
 (fk:∀p,MapsTo (f p) S K)(hk:∀p,MapsTo (h p) S K)(ctrl:OriginalSharpAnnularJetControl S step f h):
 ∀I:List Ix4,∃C≥0,∀p,∀z∈S,|gncActualOrdinaryWord I (F ∘ f p) z-gncActualOrdinaryWord I (F ∘ h p) z|≤C*step p:=by
 classical
 have dis:Disjoint Uᶜ K:=disjoint_left.2 fun x hU hK=>hU (ku hK)
 obtain ⟨χ,h0,h1,_⟩:=exists_contMDiffMap_zero_one_nhds_of_isClosed (n:=⊤) 𝓘(ℝ,X) uo.isClosed_compl kc.isClosed dis
 let L:=fun x:X=>χ x*F x
 have lc:ContDiff ℝ ∞ L:=by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases inside:x∈U
  · exact ((contMDiff_iff_contDiff.mp χ.contMDiff).contDiffAt.mul (Fs.contDiffAt (uo.mem_nhds inside)))
  · have vanish:∀ᶠ y in 𝓝 x,χ y=0:=h0.filter_mono (nhds_le_nhdsSet inside)
    exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq (vanish.mono fun y hy=>by change χ y*F y=0;rw [hy,zero_mul])
 obtain ⟨B,_,_,_,values⟩:=ctrl []
 let B₀:=Metric.closedBall (0:X) B
 have fb(p:P):MapsTo (f p) S B₀:=fun z hz=>by simpa only [B₀,Metric.mem_closedBall,dist_zero_right,originalSharpAnnularVectorJet] using (values p z hz).1
 have hb(p:P):MapsTo (h p) S B₀:=fun z hz=>by simpa only [B₀,Metric.mem_closedBall,dist_zero_right,originalSharpAnnularVectorJet] using (values p z hz).2.1
 have localEq(a:E→X)(z:E)(con:ContinuousAt a z)(atK:a z∈K):(F ∘ a)=ᶠ[𝓝 z](L ∘ a):=by
  have near:∀ᶠ x in 𝓝 (a z),χ x=1:=h1.filter_mono (nhds_le_nhdsSet atK)
  exact (con.tendsto.eventually near).mono fun q hq=>by dsimp [L];rw [hq,one_mul]
 intro I
 obtain ⟨C,cp,prices⟩:=all_actual_four_dimensional_words_of_a_smooth_nonlinear_parameterized_end_deformation_preserve_the_linear_physical_annulus_error S step en O oo live I (univ:Set X) B₀ isOpen_univ (isCompact_closedBall _ _) (convex_closedBall _ _) (subset_univ _) L lc.contDiffOn f h fs hs (fun _ _ _=>mem_univ _) (fun _ _ _=>mem_univ _) fb hb ctrl
 refine ⟨C,cp,?_⟩
 intro p z hz
 rw [actualNativeAnnularJetFromGerm _ _ I z (localEq _ z ((fs p).contDiffAt ((oo p).mem_nhds (live p hz))).continuousAt (fk p hz)),
     actualNativeAnnularJetFromGerm _ _ I z (localEq _ z ((hs p).contDiffAt ((oo p).mem_nhds (live p hz))).continuousAt (hk p hz))]
 exact prices p z hz
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_native_four_dimensional_end_jets_of_a_parameterized_deformation_only_need_its_compact_actual_value_range_inside_the_true_nonsingular_room
