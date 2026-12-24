import C30RSeatEndsOnEveryAttainedOverlapOfACompletedArmTheOriginalMaterialAngleAndTheSameSignedAngularWriterHaveSmoothReciprocalChangesOfCoordinatesOnTheirEntireGermsR2
import C30RSeatEndsTheRealObserverMakesTheNormalizedMovingCornerFrameSmoothThroughoutOneRoom
open Filter Set Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => (ℝ×ℝ)
local notation "Z₀" => (ℝ×(ℝ×Ω))

/-- The observer contraction normalizing the completed future leg is a smooth
angular function for the real old metric, on the very same signed chart. A
reciprocal gauge on the opposite oriented arm is therefore smooth wherever the
observer reads the actual nonzero null leg. -/
theorem one_actual_observer_and_the_original_metric_read_a_smooth_angular_normalization_of_each_leg_of_the_same_signed_material_writer
    (H:ClassificationInput (M:=M) (S:=S)){C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (J:ℝ→ℝ×C→M)(κ:ℝ)(y:C)(p:M)(j:Z₀→M)(owned:ActualPhysicalOverlapWrittenBy J κ y p j)
    (W:(x:M)→TVec x)(ws:∀m z,z∈(extChartAt STModel m).target→ContDiffAt ℝ ∞ (writtenTime W m) z):
    let b:=chartAt Ω y y;let ξ:=fun z:Ω=>((0:ℝ),0,z)
    let m:=j∘ξ;let d:=fun z:Ω=>mfderiv 𝓘(ℝ,Z₀) STModel j (ξ z)
    ∀ᶠ z in 𝓝 b,∀u:Z₀,
      let f:=fun a:Ω=> -H.g (m a) (W (m a)) (d a u)
      ContDiffAt ℝ ∞ f z ∧ (f z≠0→ContDiffAt ℝ ∞ (fun a=> (f a)⁻¹) z):=by
  classical
  intro b ξ m d
  obtain ⟨_,⟨O,oo,ob,reg,_⟩,_⟩:=owned
  let e:=extChartAt STModel p
  let F:=e ∘ j
  have xs:ContDiff ℝ ∞ ξ:=by dsimp [ξ];fun_prop
  have live:∀ᶠ a in 𝓝 b,ξ a∈O:=xs.continuous.continuousAt.tendsto.eventually (oo.mem_nhds ob)
  have fr(z:Z₀)(hz:z∈O):ContDiffAt ℝ ∞ F z:=by
    have sm:=reg z hz
    have se:ContMDiffAt STModel STModel ∞ e (j z):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using sm.1)
    exact contMDiffAt_iff_contDiffAt.mp (se.comp z sm.2)
  have link(z:Ω)(hz:ξ z∈O)(u:Z₀):fderiv ℝ F (ξ z) u=chartForward p (m z) (d z u):=by
    obtain ⟨src,js⟩:=reg _ hz
    have es:ContMDiffAt STModel STModel ∞ e (j (ξ z)):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using src)
    have ch:=mfderiv_comp_apply (ξ z) (es.mdifferentiableAt (by decide)) (js.mdifferentiableAt (by decide)) u
    rw [mfderiv_eq_fderiv] at ch
    exact ch
  filter_upwards [live] with z hz
  intro u f
  let X:=F ∘ ξ;let K:=fun z:Ω=>fderiv ℝ F (ξ z) u
  let value:=fun z:Ω=> -chartB (coordTensor H.g p) (X z) (writtenTime W p (X z)) (K z)
  have sx:ContDiffAt ℝ ∞ X z:=(fr _ hz).comp z xs.contDiffAt
  have sk:ContDiffAt ℝ ∞ K z:=(((fr _ hz).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).comp z xs.contDiffAt
  have src:m z∈e.source:=(reg (ξ z) hz).1
  have sg:ContDiffAt ℝ ∞ (fun a=>chartB (coordTensor H.g p) (X a)) z:=
    ((actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source src))).comp (f:=X) z sx
  have sv:ContDiffAt ℝ ∞ value z:=((sg.clm_apply ((ws p _ (e.map_source src)).comp (f:=X) z sx)).clm_apply sk).neg
  have nz:∀ᶠ a in 𝓝 z,ξ a∈O:=xs.continuous.continuousAt.tendsto.eventually (oo.mem_nhds hz)
  have eq:f=ᶠ[𝓝 z]value:=by
    filter_upwards [nz] with a pin
    have s:m a∈e.source:=(reg _ pin).1
    have wt:writtenTime W p (X a)=chartForward p (m a) (W (m a)):=by
      change chartForward p (e.symm (e (m a))) (W (e.symm (e (m a))))=_
      rw [e.left_inv s]
    change -H.g (m a) (W (m a)) (d a u)= -chartB (coordTensor H.g p) (e (m a)) (writtenTime W p (X a)) (fderiv ℝ F (ξ a) u)
    rw [chartB_read_at_source H.g p (m a) s,wt,link a pin u,chartBackward_forward p (m a) s,chartBackward_forward p (m a) s]
  have sf:ContDiffAt ℝ ∞ f z:=sv.congr_of_eventuallyEq eq
  exact ⟨sf,fun h=>sf.inv h⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_actual_observer_and_the_original_metric_read_a_smooth_angular_normalization_of_each_leg_of_the_same_signed_material_writer
