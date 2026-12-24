import integration_tod3.RecoveryActualNativeOriginalRankOneTensorsBeforeAnySpinOrModelCoordinates
import TOD4_ACTUAL_LORENTZ_HODGE_SQUARE_R5
import TOD2_FORWARD_MP_ACTUAL_CANONICAL_DUAL_ROTATES_SIGNED_CARTESIAN_PENCIL_M9

/-! Undo the phase on the same original Maxwell tensor before there is
a model. The original physical rest receipt already carries its Hodge
orientation. Its canonical electric member and dual are expressions in
H.F, not additional fields with a separately postulated duality relation. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford MPCenters
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def actualRecoveryUnrotateTensor {X:Type*} [TopologicalSpace X] [ChartedSpace SpaceTimeModel X]
    (F W:MetricField X) (a b:ℝ) : MetricField X:=fun x=>a • F x+b • W x

theorem actual_recovery_signed_native_Hodge_is_linear_in_both_original_fields
    (G F W:FourMatrix) (a b s:ℝ) (i j:Ix4) :
    physicalPointDual G (a • F+b • W) s i j=a*physicalPointDual G F s i j+b*physicalPointDual G W s i j := by
  have sc (B:FourMatrix) : physicalPointDual G B s i j=s*physicalPointDual G B 1 i j := by
    rw [physicalPointDual_eq_coord (fun _=>G) (fun _=>B) (0:SpaceTimeModel) s i j,
      physicalPointDual_eq_coord (fun _=>G) (fun _=>B) (0:SpaceTimeModel) 1 i j,one_mul]
  rw [sc,sc F,sc W,actual_positive_physical_dual_is_linear_same_metric]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring

theorem actual_recovery_every_phase_of_the_original_Maxwell_field_comes_with_its_true_global_dual
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside) (θ:ℝ) :
    let W:=actualOrientedDual o H.g H.F
    let E:=actualRecoveryUnrotateTensor H.F W (Real.cos θ) (-Real.sin θ)
    let G:=actualRecoveryUnrotateTensor H.F W (Real.sin θ) (Real.cos θ)
    ActualDualOn H.outside H.g E G ∧
      ∀x∈H.outside,∀v w:TVec x,H.F x v w=Real.cos θ*E x v w+Real.sin θ*G x v w := by
  intro W E G
  constructor
  · refine ⟨o,?_⟩
    intro p z hz hd i j
    let g:=coordTensor H.g p
    let f:=coordTensor H.F p
    let h:=coordTensor W p
    let s:=o.sign p z
    have wr : h z i j=physicalPointDual (g z) (f z) s i j := by
      rw [physicalPointDual_eq_coord];exact actualOrientedDual_chart_receipt o H.g H.F H.lorentz p z hz hd i j
    have rr : physicalPointDual (g z) (h z) s i j= -f z i j := by
      rw [physicalPointDual_eq_coord]
      exact (actualOrientedDual_chart_receipt o H.g W H.lorentz p z hz hd i j).symm.trans
        (actualOrientedDual_twice_chart o H.g H.F H.lorentz H.F_alt p z hz hd i j)
    have ew:coordTensor E p z=Real.cos θ • f z+(-Real.sin θ) • h z:=by ext a b;rfl
    have gw:coordTensor G p z i j=Real.sin θ*f z i j+Real.cos θ*h z i j:=rfl
    rw [gw,←physicalPointDual_eq_coord,ew,actual_recovery_signed_native_Hodge_is_linear_in_both_original_fields,
      show physicalPointDual (coordTensor H.g p z) (f z) (o.sign p z) i j=h z i j from wr.symm,
      show physicalPointDual (coordTensor H.g p z) (h z) (o.sign p z) i j= -f z i j from rr]
    ring
  · intro x _ v w
    have trig:=Real.sin_sq_add_cos_sq θ
    change H.F x v w=Real.cos θ*(Real.cos θ*(H.F x v w)+(-Real.sin θ)*(W x v w))+
      Real.sin θ*(Real.sin θ*(H.F x v w)+Real.cos θ*(W x v w))
    linear_combination -(H.F x v w)*trig

#print axioms actual_recovery_signed_native_Hodge_is_linear_in_both_original_fields
#print axioms actual_recovery_every_phase_of_the_original_Maxwell_field_comes_with_its_true_global_dual
end
end EMClassification.Tod3.Recovery
