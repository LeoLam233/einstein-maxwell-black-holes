import TOD2_FORWARD_MP_ACTUAL_ONE_ROTATED_HODGE_FOR_EVERY_MATCHED_ORIGINAL_DOC_M11

/-! The inverse-tensor direction is the natural one for a genuine
native KN rest chart. Recover all forward tensor slots and the same
physical ambient Hodge without a separate orientation or star input on
the original exterior. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Topology Tod4
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem actual_inverse_tensors_of_one_physical_diffeomorphism_produce_same_original_Hodge_everywhere
    (H:ClassificationInput (M:=M) (S:=S)) (U:Set E) (o:IsOpen U) (F:ChartDiffeo H.outside U)
    (G A D:Cov2) (ng:∀z∈U,(G z).det<0) (star:∀z∈U,physicalPointDual (G z) (A z) 1=D z)
    (pair:∀z∈U,∀u v:E,let J:=mfderiv STModel STModel F.invFun z
       H.g (F.invFun z) (J u) (J v)=chartB G z u v ∧ H.F (F.invFun z) (J u) (J v)=chartB A z u v) :
    ∃B:MetricField M,ActualDualOn H.outside H.g H.F B ∧
      ∀z∈U,∀u v:E,let J:=mfderiv STModel STModel F.invFun z
        B (F.invFun z) (J u) (J v)=chartB D z u v := by
  have xop:=H.actualOutside_isOpen
  let B:=originalNativeCartesianAmbientDual F.toFun G A
  have primal (x:M) (hx:x∈H.outside) (u v:E):
      let K:E→L[ℝ]E:=mfderiv STModel STModel F.toFun x
      H.g x u v=chartB G (F.toFun x) (K u) (K v)∧H.F x u v=chartB A (F.toFun x) (K u) (K v):=by
    intro K
    have inv:=actual_marked_open_chartDiffeo_both_same_derivative_inverses H.outside U xop o F x hx
    have eq:=pair (F.toFun x) (F.mapsTo hx) (K u) (K v)
    change H.g (F.invFun (F.toFun x)) (mfderiv STModel STModel F.invFun (F.toFun x) (K u))
      (mfderiv STModel STModel F.invFun (F.toFun x) (K v))=_ ∧
      H.F (F.invFun (F.toFun x)) (mfderiv STModel STModel F.invFun (F.toFun x) (K u))
      (mfderiv STModel STModel F.invFun (F.toFun x) (K v))=_ at eq
    have iu:(mfderiv STModel STModel F.invFun (F.toFun x) (K u):E)=u:=inv.1 u
    have iv:(mfderiv STModel STModel F.invFun (F.toFun x) (K v):E)=v:=inv.1 v
    let g₀:=fun (t:M) (v w:E)=>H.g t v w
    let f₀:=fun (t:M) (v w:E)=>H.F t v w
    change g₀ (F.invFun (F.toFun x)) _ _=_ ∧ f₀ (F.invFun (F.toFun x)) _ _=_ at eq
    rwa [iu,iv,F.left_inv hx] at eq
  refine ⟨B,original_same_native_cartesian_pullback_recognizes_true_ambient_dual H.outside xop F.toFun F.smooth
    (fun x hx=>(actual_marked_open_chartDiffeo_both_same_derivative_inverses H.outside U xop o F x hx).2.2)
    H.g H.F H.lorentz G A (fun _ hx=>ng _ (F.mapsTo hx)) (fun x X u v=>(primal x X u v).1)
    (fun x X u v=>(primal x X u v).2),?_⟩
  intro z hz u v J
  let x:=F.invFun z
  let K:E→L[ℝ]E:=mfderiv STModel STModel F.toFun x
  have inv:=actual_marked_open_chartDiffeo_both_same_derivative_inverses H.outside U xop o F x (F.mapsInv hz)
  have a:F.toFun x=z:=F.right_inv hz
  have reciprocal : RightInverse J K := by
    have r:=inv.2.1
    change RightInverse (mfderiv STModel STModel F.invFun (F.toFun x)) K at r
    rwa [a] at r
  let Q:Cov2:=fun q=>physicalPointDual (G q) (A q) 1
  have b:=original_native_cartesian_ambient_dual_pair F.toFun G A x (J u) (J v)
  change B x (J u) (J v)=chartB Q (F.toFun x) (K (J u)) (K (J v)) at b
  rw [a,reciprocal u,reciprocal v] at b
  exact b.trans (congrArg (fun q:FourMatrix=>chartB (fun _=>q) z u v) (star z hz))

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_inverse_tensors_of_one_physical_diffeomorphism_produce_same_original_Hodge_everywhere
