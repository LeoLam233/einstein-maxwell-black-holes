import integration_tod3.StationaryActualAffinePhysicalBox

/-! Differential and stationary receipts for the same actual local
physical DOC chart. They are production inputs for the §5 equation
and potential adapters, not unproved properties of a chosen f. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryPrimitive
open scoped Manifold Topology ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p : H.outside}

def ActualAffinePhysicalBox.dom (W : ActualAffinePhysicalBox H p) : Set SpaceTimeModel :=
  actualAffineTimeCell W.q W.radius

def ActualAffinePhysicalBox.coordinates (W : ActualAffinePhysicalBox H p) (x : SpaceTimeModel) :
    SpaceTimeModel := extChartAt STModel p.val (W.read x).val

def actualOriginalCoordinateDomain (H : ClassificationInput (M:=M) (S:=S)) (p : M) :
    Set SpaceTimeModel := (extChartAt STModel p).target ∩ (extChartAt STModel p).symm ⁻¹' H.outside

theorem actualOriginalCoordinateDomain_open (H : ClassificationInput (M:=M) (S:=S)) (p : M) :
    IsOpen (actualOriginalCoordinateDomain H p) :=
  (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) H.actualOutside_isOpen

theorem ActualAffinePhysicalBox.dom_open (W : ActualAffinePhysicalBox H p) :
    IsOpen W.dom := (actual_affineTimeCell_geometry W.q W.radius W.radius_pos).1

theorem ActualAffinePhysicalBox.chart_original_domain
    (W : ActualAffinePhysicalBox H p) : MapsTo W.coordinates W.dom (actualOriginalCoordinateDomain H p.val) := by
  intro x hx
  let a := extChartAt STModel p.val
  exact ⟨a.map_source (W.physical x hx),by
    change a.symm (a (W.read x).val)∈H.outside
    rw [a.left_inv (W.physical x hx)]
    exact (W.read x).property⟩

theorem ActualAffinePhysicalBox.coordinates_smooth
    (W : ActualAffinePhysicalBox H p) : ContDiffOn ℝ ∞ W.coordinates W.dom := by
  have hP : ContMDiffOn STModel STModel ∞ (fun y=>(W.read y).val) W.dom :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn W.smooth
  exact contMDiffOn_iff_contDiffOn.mp (contMDiffOn_extChartAt.comp hP (fun x hx=>by
    change (W.read x).val∈(chartAt SpaceTimeModel p.val).source
    have A := W.physical x hx
    simpa only [extChartAt_source] using A))

theorem actual_writtenFixedFlow_smoothAt
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (t : ℝ) (x : SpaceTimeModel)
    (hx : x∈(extChartAt STModel p).target)
    (ht : H.flow.eval t ((extChartAt STModel p).symm x)∈(extChartAt STModel p).source) :
    ContDiffAt ℝ ∞ (fun y=>Tod4.chartWrittenFlow H.flow p (t,y)) x := by
  let a := extChartAt STModel p
  let G := fun y=>H.flow.eval t (a.symm y)
  let B := a.target ∩ G ⁻¹' a.source
  have h0 : ContMDiffOn STModel STModel ∞ a.symm a.target := contMDiffOn_extChartAt_symm p
  have h1 : ContMDiffOn STModel STModel ∞ G a.target := by
    have T : ContMDiff STModel (RModel.prod STModel) ∞ (fun z : M=>(t,z)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (H.flow_smooth.comp T).comp_contMDiffOn h0
  have Bo : IsOpen B := h1.continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target p) (isOpen_extChartAt_source p)
  have Hx : x∈B := ⟨hx,ht⟩
  have c : ContMDiffOn STModel STModel ∞ (fun y=>a (G y)) B :=
    contMDiffOn_extChartAt.comp (h1.mono (fun y hy=>hy.1)) (fun y hy=>by
      change G y∈(chartAt SpaceTimeModel p).source
      have J : G y∈(extChartAt STModel p).source := hy.2
      simpa only [extChartAt_source] using J)
  exact (contMDiffOn_iff_contDiffOn.mp c).contDiffAt (Bo.mem_nhds Hx)

theorem ActualAffinePhysicalBox.translation_written
    (W : ActualAffinePhysicalBox H p) (x : SpaceTimeModel) (hx : x∈W.dom) (t : ℝ) :
    W.coordinates (x+t • eAxis 0)=Tod4.chartWrittenFlow H.flow p.val (t,W.coordinates x) := by
  let a := extChartAt STModel p.val
  change a (W.read (x+t • eAxis 0)).val=a (H.flow.eval t (a.symm (a (W.read x).val)))
  rw [W.shift,a.left_inv (W.physical x hx)]

theorem ActualAffinePhysicalBox.generator_coordinate
    (W : ActualAffinePhysicalBox H p) (x : SpaceTimeModel) (hx : x∈W.dom) :
    fderiv ℝ W.coordinates x (eAxis 0)=Tod4.writtenGenerator H.flow p.val (W.coordinates x) := by
  have j := (W.coordinates_smooth x hx).contDiffAt (W.dom_open.mem_nhds hx)
  exact actual_affine_chart_time_is_original H p.val W.coordinates x
    (j.differentiableAt (by simp)) (W.chart_original_domain hx).1
    (Filter.Eventually.of_forall (W.translation_written x hx))

theorem ActualAffinePhysicalBox.stationary_original_tensor
    (W : ActualAffinePhysicalBox H p) (B : MetricField M) (hB : StationaryTensor H.flow B)
    (i j : Ix4) :
    translationInvariantOn (eAxis 0) (fun y=>actualCoordinatePull W.coordinates
      (coordTensor B p.val) y i j) W.dom := by
  intro t x hx ht
  have tS : H.flow.eval t ((extChartAt STModel p.val).symm (W.coordinates x))∈
      (extChartAt STModel p.val).source := by
    have dx : (extChartAt STModel p.val).symm (W.coordinates x)=(W.read x).val :=
      (extChartAt STModel p.val).left_inv (W.physical x hx)
    rw [dx,←W.shift]
    exact W.physical _ ht
  have gg := actual_writtenFixedFlow_smoothAt H p.val t (W.coordinates x)
    (W.chart_original_domain hx).1 tS
  have ev : ∀ᶠ y in 𝓝 x,y∈W.dom := W.dom_open.mem_nhds hx
  exact actual_stationary_pull_on_affine_box H B hB p.val W.coordinates x t
    (W.chart_original_domain hx).1 tS
    (((W.coordinates_smooth x hx).contDiffAt ev).differentiableAt (by simp))
    (((W.coordinates_smooth _ ht).contDiffAt (W.dom_open.mem_nhds ht)).differentiableAt (by simp))
    (gg.differentiableAt (by simp))
    (ev.mono (fun y hy=>W.translation_written y hy t)) i j

#print axioms ActualAffinePhysicalBox.chart_original_domain
#print axioms ActualAffinePhysicalBox.generator_coordinate
#print axioms ActualAffinePhysicalBox.stationary_original_tensor
end
end EMClassification.Tod3.ChartCovariance

