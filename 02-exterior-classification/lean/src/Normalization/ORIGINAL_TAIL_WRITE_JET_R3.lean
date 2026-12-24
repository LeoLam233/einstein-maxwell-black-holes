import DOC_ACTUAL_TAIL_COORDINATE_INVERSE_R4
import TOD2_NORM_ACTUAL_KILLING_FLOW_R2
import TOD2_NORM_ORIGINAL_FAR_CHART_GERM

/-! Smoothness of the original near-cut stationary writing,
on any physical target chart. The source may differ; the
real flow never needs to stay in one chart globally. -/
namespace EMClassification
open Set Filter Function
open scoped Manifold Topology ContDiff
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2300000

local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_original_tailWrite_contDiffAt
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (t : ℝ) (x : E)
    (hx : H.R<‖x‖) (hp : H.tailSweep (t,x)∈(extChartAt STModel p).source) :
    ContDiffAt ℝ ∞ (H.tailWrite p) (t,x) := by
  let q := H.selectedEnd.ι x
  let e := extChartAt STModel q
  let ep := extChartAt STModel p
  let j := H.endMap q
  have hsource : H.selectedEnd.ι x∈e.source := mem_extChartAt_source q
  have hc : ContDiffAt ℝ ∞ j x := H.norm_actual_original_endMap_contDiffAt_top q hx hsource
  let Φ := fun a:ℝ×V4=>H.flow.eval a.1 (e.symm a.2)
  let X := (univ:Set ℝ) ×ˢ e.target
  let Y := X ∩ Φ ⁻¹' ep.source
  have Xo : IsOpen X := isOpen_univ.prod (isOpen_extChartAt_target q)
  have continuous : ContinuousOn Φ X :=
    H.flow_smooth.continuous.continuousOn.comp
      (continuous_fst.continuousOn.prodMk
        ((continuousOn_extChartAt_symm q).comp continuous_snd.continuousOn (fun _ h=>h.2)))
      (fun _ _=>mem_univ _)
  have Yo : IsOpen Y := continuous.isOpen_inter_preimage Xo (isOpen_extChartAt_source p)
  have point : (t,j x)∈Y := by
    refine ⟨⟨mem_univ _,e.map_source hsource⟩,?_⟩
    change H.flow.eval t (e.symm (e (H.selectedEnd.ι x)))∈ep.source
    rw [e.left_inv hsource]
    exact hp
  let W := fun a:ℝ×V4=>H.stationWrite a.1 q p a.2
  have writing : ContDiffOn ℝ ∞ W Y :=
    stationary_written_joint_contDiffOn_top H.flow H.flow_smooth q p Y
      (fun _ ha=>ha.1.2) (fun a ha=>by
        have h : Φ a∈ep.source := ha.2
        simpa only [Φ,ep,extChartAt_source] using h)
  let J := fun a:ℝ×E=>(a.1,j a.2)
  have jt : ContDiffAt ℝ ∞ (fun a:ℝ×E=>j a.2) (t,x) :=
    ContDiffAt.comp (g:=j) (f:=Prod.snd) (t,x) hc contDiffAt_snd
  have Jreg : ContDiffAt ℝ ∞ J (t,x) := contDiffAt_fst.prodMk jt
  have C : ContDiffAt ℝ ∞ (W∘J) (t,x) :=
    ContDiffAt.comp (g:=W) (f:=J) (t,x) ((writing _ point).contDiffAt (Yo.mem_nhds point)) Jreg
  apply C.congr_of_eventuallyEq
  have last : ∀ᶠ y:E in 𝓝 x,H.selectedEnd.ι y∈e.source := by
    have U : IsOpen (normEndTailGerm H q H.R) :=
      H.norm_original_tailGerm_open q H.R H.beyond_original_radius.le
    exact (U.eventually_mem (show x∈normEndTailGerm H q H.R from ⟨hx,hsource⟩)).mono
      (fun _ a=>a.2)
  filter_upwards [continuous_snd.continuousAt.eventually last] with a ha
  change ep (H.flow.eval a.1 (H.selectedEnd.ι a.2))=
    ep (H.flow.eval a.1 (e.symm (e (H.selectedEnd.ι a.2))))
  rw [e.left_inv ha]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_tailWrite_contDiffAt

