import integration_tod3.RestActualInnerCornerContinuationKilling
import TOD6_OTHER_END_ACTUAL_TWO_SIDED_CLOSURE_ORBIT_CONORMALS
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- Differentiate at a genuine physical point of the selected side
using the exact written Killing generator. The local stationarity input
is only that the short original orbit stays in the closure. -/
theorem other_end_actual_written_Killing_annihilates_same_signed_constraints
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (A U : Set M) (hO : IsOpen U)
    (f g : SpaceTimeModel → ℝ) 
    
    (hSign : ∀ q ∈ A ∩ U, 0 ≤ f (extChartAt STModel p q) ∧ 0 ≤ g (extChartAt STModel p q))
    (z : SpaceTimeModel) (hz : z ∈ (extChartAt STModel p).target)
    (hq : (extChartAt STModel p).symm z ∈ U)
    (hC : ∀ᶠ s in 𝓝 (0:ℝ),
      H.flow.eval s ((extChartAt STModel p).symm z) ∈ closure A)
    (hf : ContinuousOn f (extChartAt STModel p '' U)) (hg : ContinuousOn g (extChartAt STModel p '' U))
    (hF : DifferentiableAt ℝ f z) (hG : DifferentiableAt ℝ g z)
    (hF0 : f z = 0) (hG0 : g z = 0) :
    fderiv ℝ f z (Tod4.writtenGenerator H.flow p z) = 0 ∧
    fderiv ℝ g z (Tod4.writtenGenerator H.flow p z) = 0 := by
  let e := extChartAt STModel p
  let q := e.symm z
  let c := fun t : ℝ => H.flow.eval t q
  let V := Tod4.writtenGenerator H.flow p z
  have hK : HasDerivAt (e ∘ c) V 0 := by
    change HasDerivAt (fun t : ℝ => e (c t)) V 0
    unfold V
    rw [Tod4.writtenGenerator_eq_actual H p z hz]
    exact Tod4.writtenTime_hasDerivAt_actualT H p z hz
  have hc0 : c 0 = q := H.flow.zero q
  have hZ0 : (e ∘ c) 0 = z := by change e (c 0) = z; rw [hc0]; exact e.right_inv hz
  have hQ : q ∈ U ∩ e.source := ⟨hq,e.map_target hz⟩
  have hQO : IsOpen (U ∩ e.source) := hO.inter (isOpen_extChartAt_source p)
  have hc : Continuous c := H.flow_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hcN : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ U ∩ e.source := hc.continuousAt (hQO.mem_nhds (hc0.symm ▸ hQ))
  have hB (a : SpaceTimeModel → ℝ) (ha : ContinuousOn a (e '' U))
      (hA : ∀ x ∈ A ∩ U, 0 ≤ a (e x)) (x : M)
      (hx : x ∈ U ∩ e.source) (hxc : x ∈ closure A) :
      0 ≤ a (e x) := by
    let _ : NeBot (𝓝[A] x) := mem_closure_iff_nhdsWithin_neBot.mp hxc
    have hu : ∀ᶠ w in 𝓝[A] x, w ∈ U := nhdsWithin_le_nhds (hO.mem_nhds hx.1)
    have hL : ∀ᶠ w in 𝓝[A] x, a (e w) ∈ Ici (0:ℝ) := by
      filter_upwards [hu,self_mem_nhdsWithin] with w hw hz
      exact hA w ⟨hz,hw⟩
    have haE : ContinuousOn (a ∘ e) (U ∩ e.source) :=
      ha.comp ((continuousOn_extChartAt p).mono inter_subset_right) (fun w hw => ⟨w,hw.1,rfl⟩)
    exact isClosed_Ici.mem_of_tendsto
      ((haE.continuousAt (hQO.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds) hL
  have one (a : SpaceTimeModel → ℝ) (ha : ContinuousOn a (e '' U))
      (hA : ∀ x ∈ A ∩ U, 0 ≤ a (e x)) (haD : DifferentiableAt ℝ a z) (ha0 : a z = 0) :
      fderiv ℝ a z V = 0 := by
    have hMin : IsLocalMin (a ∘ (e ∘ c)) (0:ℝ) := by
      filter_upwards [hcN,hC] with t ht hcl
      change a ((e ∘ c) 0) ≤ a (e (c t))
      rw [hZ0,ha0]
      exact hB a ha hA (c t) ht hcl
    have hA' : HasFDerivAt a (fderiv ℝ a z) ((e ∘ c) 0) :=
      hZ0.symm ▸ haD.hasFDerivAt
    exact hMin.hasDerivAt_eq_zero (hA'.comp_hasDerivAt 0 hK)
  exact ⟨one f hf (fun x hx => (hSign x hx).1) hF hF0,
    one g hg (fun x hx => (hSign x hx).2) hG hG0⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_written_Killing_annihilates_same_signed_constraints