import TOD2_NORM_ACTUAL_KILLING_FLOW_R2
import TOD2_NORM_ACTUAL_CUT_SHAPE_R2
import Mathlib.Tactic.Ring

/-! Read f,b,h at time zero in the flow of the actual Killing
field through the original cut. The immersion and metric stay
the same, so the null-tail lapse and shift are not new data. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 4900000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

def normCutStationaryCoordinates (Q : ℝ×F→F) (j : E→F) (p : ℝ×E) : F :=
  Q (p.1,j p.2)

theorem norm_cut_stationary_coordinates_actual_time_spatial
    (Q : ℝ×F→F) (j : E→F) (x : E)
    (hQ : DifferentiableAt ℝ Q (0,j x)) (hj : DifferentiableAt ℝ j x)
    (id : (fun z=>Q (0,z))=ᶠ[𝓝 (j x)] (fun z : F => z))
    (t : ℝ) (u : E) :
    fderiv ℝ (normCutStationaryCoordinates Q j) (0,x) (t,u) =
      t • normWrittenFlowV Q (j x)+fderiv ℝ j x u := by
  let H := fun p:ℝ×E=>(p.1,j p.2)
  let L := (ContinuousLinearMap.fst ℝ ℝ E).prod
    ((fderiv ℝ j x).comp (ContinuousLinearMap.snd ℝ ℝ E))
  have hH : HasFDerivAt H L (0,x) :=
    hasFDerivAt_fst.prodMk (hj.hasFDerivAt.comp (0,x) hasFDerivAt_snd)
  have d := hQ.hasFDerivAt.comp (0,x) hH
  have S : fderiv ℝ Q (0,j x) (0,fderiv ℝ j x u)=fderiv ℝ j x u := by
    let K := (ContinuousLinearMap.inr ℝ ℝ F).comp (fderiv ℝ j x)
    have J : HasFDerivAt (fun y:E=>((0:ℝ),j y)) K x :=
      (ContinuousLinearMap.inr ℝ ℝ F).hasFDerivAt.comp x hj.hasFDerivAt
    have F0 : HasFDerivAt (fun y=>Q (0,j y)) ((fderiv ℝ Q (0,j x)).comp K) x :=
      hQ.hasFDerivAt.comp x J
    have e : (fun y=>Q (0,j y))=ᶠ[𝓝 x] j := hj.continuousAt.eventually id
    have F1 : HasFDerivAt j ((fderiv ℝ Q (0,j x)).comp K) x :=
      F0.congr_of_eventuallyEq e.symm
    exact congrArg (fun A:E→L[ℝ]F=>A u) (F1.unique hj.hasFDerivAt)
  change fderiv ℝ (Q∘H) (0,x) (t,u)=_
  rw [d.fderiv]
  change fderiv ℝ Q (0,j x) (t,fderiv ℝ j x u)=_
  rw [show ((t,fderiv ℝ j x u):ℝ×F)=t • ((1,0):ℝ×F)+(0,fderiv ℝ j x u) by ext <;> simp,
    map_add,map_smul,S]
  rfl

theorem norm_cut_stationary_matrix_algebra
    (B : ChartBilinear) (T : F) (J : E→L[ℝ]F)
    (sym : ∀u v,B u v=B v u) (t s : ℝ) (u v : E) :
    let f := -B T T
    let b := fun w=>B T (J w)
    let h := fun w z=>B (J w) (J z)
    B (t • T+J u) (s • T+J v) = -f*t*s+t*b v+s*b u+h u v := by
  dsimp only
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,sym (J u) T]
  ring

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_original_cut_time_block_is_actual_T_and_h
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : E)
    (hx : H.R<‖x‖) (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source)
    (t s : ℝ) (u v : E) :
    let j := H.endMap p
    let G := coordTensor H.g p
    let Q := H.normWrittenOriginalFlow p
    let V := chartForward p (H.selectedEnd.ι x) (H.T (H.selectedEnd.ι x))
    let J := fderiv ℝ j x
    let b (w : E) := chartB G (j x) V (J w)
    let f := -H.g (H.selectedEnd.ι x) (H.T (H.selectedEnd.ι x)) (H.T (H.selectedEnd.ι x))
    let Y := fderiv ℝ (normCutStationaryCoordinates Q j) (0,x)
    chartB G (j x) (Y (t,u)) (Y (s,v)) =
      -f*t*s+t*b v+s*b u+endMatrixPair (H.endMetric x) u v := by
  intro j G Q V J b f Y
  let e := extChartAt STModel p
  have target : j x∈e.target := e.map_source hp
  have D (a : ℝ) (w : E) : Y (a,w)=a • V+J w := by
    have h₁ := (H.norm_original_written_flow_smooth p target).differentiableAt (by simp)
    have h₂ := (H.norm_actual_original_endMap_contDiffAt_top p hx hp).differentiableAt (by simp)
    have H₀ := H.norm_original_stationary_identity_written p target
    have W := norm_cut_stationary_coordinates_actual_time_spatial Q j x h₁ h₂ H₀ a w
    have idV : normWrittenFlowV Q (j x)=V := by
      rw [H.norm_original_generator_is_same_T p target]
      have readAt : e.symm (j x)=H.selectedEnd.ι x := e.left_inv hp
      change chartForward p (e.symm (j x)) (H.T (e.symm (j x)))=V
      rw [readAt]
    rw [idV] at W
    exact W
  rw [D,D]
  have h := norm_cut_stationary_matrix_algebra (chartB G (j x)) V J
    (chartB_symm H.g H.lorentz p (j x)) t s u v
  dsimp only at h
  have q : -chartB G (j x) V V=f := by
    exact congrArg (fun a:ℝ=> -a)
      (H.chartPair p hp (H.T (H.selectedEnd.ι x)) (H.T (H.selectedEnd.ι x)))
  have m : chartB G (j x) (J u) (J v)=endMatrixPair (H.endMetric x) u v :=
    (norm_cut_true_metric_all_slots G j H.endMetric x u v (Filter.Eventually.self_of_nhds (H.endMetric_germ p hx hp))).symm
  rw [h,q,m]

end
end EMClassification
#print axioms EMClassification.norm_cut_stationary_coordinates_actual_time_spatial
#print axioms EMClassification.ClassificationInput.norm_original_cut_time_block_is_actual_T_and_h

