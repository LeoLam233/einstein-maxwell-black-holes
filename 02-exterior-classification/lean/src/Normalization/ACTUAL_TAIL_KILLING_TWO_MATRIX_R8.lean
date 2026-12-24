import TOD2_NORM_ACTUAL_TAIL_CHART_ORIENTATION_GERM_R5
import TOD2_NORM_ACTUAL_FLOWBOX_CONTRACTION_TRANSPORT_R7
import TOD4_ORIGINAL_KOMAR_DUAL_STATIONARITY_R4

/-! The fixed product d(gT) is the actual original exterior
derivative after a nonlinear written change of coordinates.
Differentiating one pullback germ makes the Hessian terms
cancel. Neither the Killing form nor the twist is redefined
independently of the original metric. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2500000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

def normRealTailKillingOne : SectionCovector V4 :=
  fun y=>chartB (H.normRealTailWrittenTensor H.g) y (eAxis 0)

def normRealTailKillingTwo : Cov2 :=
  fun y i j=>sectionExteriorAt H.normRealTailKillingOne y (eAxis i) (eAxis j)

theorem norm_ambient_KillingTwo_is_actual_chart_lower_exterior
    (p : M) (x U W : V4) (hx : x∈(extChartAt STModel p).target) :
    let G := coordTensor H.g p
    let V := writtenGenerator H.flow p
    let A : SectionCovector V4 := fun y=>chartB G y (V y)
    DifferentiableAt ℝ A x ∧
      chartB (writtenKillingTwo G V) x U W=sectionExteriorAt A x U W := by
  intro G V A
  let e := extChartAt STModel p
  let B := physicalOneCoord H.g H.T p
  have g : A=ᶠ[𝓝 x] B := by
    filter_upwards [(isOpen_extChartAt_target p).eventually_mem hx] with y hy
    apply ContinuousLinearMap.ext
    intro u
    change chartB G y (V y) u=B y u
    have eqV : V y=mfderiv STModel STModel e (e.symm y) (H.T (e.symm y)) :=
      writtenGenerator_eq_actual H p y hy
    change chartB (coordTensor H.g p) y (V y) u=B y u
    rw [chartB_physical]
    change H.g (e.symm y) _
      (mfderiv STModel STModel e.symm y u)=B y u
    rw [eqV,physicalTangent_chart_right_inverse p y hy (H.T (e.symm y))]
    rfl
  have dB : DifferentiableAt ℝ B x := actualPhysicalOneCoord_differentiable H H.g H.g_smooth p x hx
  have read : writtenKillingTwo G V x=coordTensor (actualExteriorOne (fun y=>H.g y (H.T y))) p x := by
    ext i j
    exact (actualKillingTwo_is_exteriorOne H p x hx i j).symm
  refine ⟨dB.congr_of_eventuallyEq g,?_⟩
  have R : chartB (writtenKillingTwo G V) x U W=
      chartB (coordTensor (actualExteriorOne (fun y=>H.g y (H.T y))) p) x U W := by
    unfold chartB
    rw [read]
  rw [R,actualOriginalKillingTwo_readBilinear H p x U W hx]
  unfold exteriorOneAt sectionExteriorAt
  rw [g.fderiv_eq]

theorem norm_real_tail_KillingTwo_actual_matrix_pull
    (p : M) (z : V4) (hx : H.R<‖(normOriginalTailFrame.symm z).2‖)
    (hp : H.tailSweep (normOriginalTailFrame.symm z)∈(extChartAt STModel p).source) :
    let P := H.normRealTailChart p
    let J := fluxTransferMatrix (fderiv ℝ P z)
    let G := coordTensor H.g p
    let V := writtenGenerator H.flow p
    H.normRealTailKillingTwo z=J.transpose*writtenKillingTwo G V (P z)*J := by
  intro P J G V
  let A : SectionCovector V4 := fun y=>chartB G y (V y)
  have ht : P z∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  have rP : ContDiffAt ℝ 2 P z := (H.norm_real_tailChart_CTop p z hx hp).of_le (by simp)
  have W := H.norm_actual_tail_chart_source_germ p z H.R le_rfl hx hp
  have eq : H.normRealTailKillingOne=ᶠ[𝓝 z] sectionPullOne P A := by
    filter_upwards [W] with y hy
    have chart : fderiv ℝ P y (eAxis 0)=V (P y) :=
      H.norm_real_tailChart_generator_exact p y hy.1 hy.2
    have geom : let D := fluxTransferMatrix (fderiv ℝ P y)
        H.normRealTailWrittenTensor H.g y=D.transpose*G (P y)*D :=
      H.norm_real_tailChart_matrix_pull H.g H.metric_stationary p y hy.1 hy.2
    exact norm_chart_time_contraction_from_actual_matrix P V (H.normRealTailWrittenTensor H.g)
      G y chart geom
  have d : DifferentiableAt ℝ A (P z) :=
    (H.norm_ambient_KillingTwo_is_actual_chart_lower_exterior p (P z) 0 0 ht).1
  ext i j
  unfold J
  rw [fluxTransferMatrix_pair]
  have active := (H.norm_ambient_KillingTwo_is_actual_chart_lower_exterior p (P z)
    (fderiv ℝ P z (eAxis i)) (fderiv ℝ P z (eAxis j)) ht).2
  rw [active]
  change sectionExteriorAt H.normRealTailKillingOne z (eAxis i) (eAxis j)=_
  have Q : sectionExteriorAt H.normRealTailKillingOne z=
      sectionExteriorAt (sectionPullOne P A) z := by
    unfold sectionExteriorAt
    rw [eq.fderiv_eq]
  rw [Q]
  exact sectionExteriorOne_pull P A z (eAxis i) (eAxis j) rP d

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_ambient_KillingTwo_is_actual_chart_lower_exterior
#print axioms EMClassification.ClassificationInput.norm_real_tail_KillingTwo_actual_matrix_pull

