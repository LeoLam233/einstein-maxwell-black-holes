import TOD2_REALIZATION_ACTUAL_WRITTEN_INVERSE_TRANSPORTS_SAME_COVARIANT_FIELDS_R4
import TOD2_REALIZATION_ACTUAL_SOURCE_SUBTYPE_TRUE_WRITTEN_INVERSE_R4

/-! An arbitrary receiving chart has exactly the tensor obtained
from the genuine physical derivatives of the regular source map. -/
namespace EMClassification.ConverseGlue
open Set Function Filter TopologicalSpace EMClassification.Tod3.ChartCovariance
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
local notation "E" => SpaceTimeModel

theorem actual_coordTensor_bilinear_uses_exact_backward_tangents
    {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
    (g:MetricField M) (p y:M) (Y:y∈(extChartAt STModel p).source) (u v:E) :
    chartB (coordTensor g p) (extChartAt STModel p y) u v=
      g y (chartBackward p y u) (chartBackward p y v) := by
  let e:=extChartAt STModel p
  let B:E→L[ℝ]E→L[ℝ]ℝ:=g y
  let A:E→L[ℝ]E:=chartBackward p y
  have Z : e.symm (e y)=y:=e.left_inv Y
  have c (i j:Ix4) : coordTensor g p (e y) i j=B (A (eAxis i)) (A (eAxis j)) := by
    have Cg : (show E→L[ℝ]E→L[ℝ]ℝ from g (e.symm (e y)))=B :=
      congrArg (fun z:M=>(show E→L[ℝ]E→L[ℝ]ℝ from g z)) Z
    change (show E→L[ℝ]E→L[ℝ]ℝ from g (e.symm (e y))) (A (eAxis i)) (A (eAxis j))=_
    exact congrArg (fun a:E→L[ℝ]E→L[ℝ]ℝ=>a (A (eAxis i)) (A (eAxis j))) Cg
  change chartB (coordTensor g p) (e y) u v=B (A u) (A v)
  rw [chartB_eval]
  conv_rhs => rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [c,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>?_))
  ring

theorem actual_native_written_pull_has_exact_original_two_tangent_slots
    {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
    (U:Opens E) (f:U→M) (x:U) (p:M)
    (H:ContMDiff STModel STModel ∞ f) (Y:f x∈(extChartAt STModel p).source)
    (g:MetricField M) (i j:Ix4) :
    let a:=extChartAt STModel x
    let e:=extChartAt STModel p
    let W:=e∘f∘a.symm
    actualCoordinatePull W (coordTensor g p) x.val i j=
      g (f x) (mfderiv STModel STModel f x (eAxis i))
        (mfderiv STModel STModel f x (eAxis j)) := by
  intro a e W
  obtain ⟨SD,FV,FD⟩:=actual_open_model_map_in_true_receiving_chart_has_exact_written_derivative U f x p H Y
  have K := actual_coordinate_pull_reads_same_true_bilinear W (coordTensor g p) x.val
    (SD.differentiableAt (by simp)) (eAxis i) (eAxis j)
  rw [chartB_axes] at K
  let u:E:=mfderiv STModel STModel f x (eAxis i)
  let v:E:=mfderiv STModel STModel f x (eAxis j)
  let J:E→L[ℝ]E:=chartForward p (f x)
  have V₀ : W x.val=e (f x):=FV
  have D₀ : fderiv ℝ W x.val=J.comp (mfderiv STModel STModel f x):=FD
  have R (k:Ix4) : fderiv ℝ W x.val (eAxis k)=
      J (show E from mfderiv STModel STModel f x (eAxis k)) :=
    congrArg (fun A:E→L[ℝ]E=>A (eAxis k)) D₀
  change actualCoordinatePull W (coordTensor g p) x.val i j=g (f x) u v
  calc
    _=chartB (coordTensor g p) (W x.val) (fderiv ℝ W x.val (eAxis i))
        (fderiv ℝ W x.val (eAxis j)):=K
    _=chartB (coordTensor g p) (e (f x)) (J u) (J v):=by rw [V₀,R i,R j]
    _=g (f x) (chartBackward p (f x) (J u)) (chartBackward p (f x) (J v)):=
      actual_coordTensor_bilinear_uses_exact_backward_tangents g p (f x) Y (J u) (J v)
    _=g (f x) u v:=congrArg₂ (fun u v:E=>(show ℝ from g (f x) u v))
      (chartBackward_forward p (f x) Y u) (chartBackward_forward p (f x) Y v)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_coordTensor_bilinear_uses_exact_backward_tangents
#print axioms EMClassification.ConverseGlue.actual_native_written_pull_has_exact_original_two_tangent_slots
