import TOD2_REALIZATION_MP_ACTUAL_NATIVE_CARTESIAN_TWO_FIELDS_STATIONARY_R4
import TOD2_REALIZATION_MP_ACTUAL_EXACT_ELECTROVAC_AND_DIRECTED_DOC_ASSEMBLY_R5
import TOD2_REALIZATION_ACTUAL_FLOW_TRUE_COMPLETE_GENERATOR_FROM_JOINT_R3

/-! The time-zero generator of the real glued action is the
very same original Cartesian timelike e0 column on its exterior. -/
namespace EMClassification.MPCenters
open Set Function Topology TopologicalSpace ConverseGlue KNConverse
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1570000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_native_cartesian_true_time_generator_is_exact_e0
    (P:MPCenters k) (x:P.actualMPExteriorOpen) :
    (show E from velocity (fun t=>P.mpActualNativeCartesianTimeTranslation t x) 0)=eAxis 0 := by
  let X:=P.actualMPExteriorOpen
  let f:=fun t:ℝ=>P.mpActualNativeCartesianTimeTranslation t x
  let p:=Subtype.val (p:=fun y:E=>y∈X)
  have fd : MDifferentiableAt RModel STModel f (0:ℝ) :=
    ((P.mp_actual_original_Cartesian_time_shift_is_jointly_smooth.comp
      (contMDiff_id.prodMk contMDiff_const)).contMDiffAt).mdifferentiableAt (by simp)
  have pd : MDifferentiableAt STModel STModel p (f 0):=
    (contMDiff_subtype_val (I:=STModel) (U:=X) (n:=∞)).contMDiffAt.mdifferentiableAt (by simp)
  have W : HasDerivAt (p∘f) (eAxis 0) (0:ℝ) := by
    have H:=((hasDerivAt_id (0:ℝ)).smul_const (eAxis 0)).add_const x.val
    change HasDerivAt (fun t:ℝ=>t • eAxis 0+x.val) (eAxis 0) (0:ℝ)
    simpa only [id_eq,one_smul] using H
  have E₀ : (show E from mfderiv RModel STModel (p∘f) (0:ℝ) (1:ℝ))=eAxis 0 := by
    rw [mfderiv_eq_fderiv]
    exact W.hasFDerivAt.fderiv ▸ ContinuousLinearMap.toSpanSingleton_apply_one ℝ (eAxis 0)
  have C:=mfderiv_comp_apply (0:ℝ) pd fd (1:ℝ)
  have J:=actual_euclidean_open_subtype_inclusion_derivative_is_true_identity X (f 0)
    (mfderiv RModel STModel f (0:ℝ) (1:ℝ))
  exact (C.trans J).symm.trans E₀

theorem mp_actual_original_glued_generator_reads_native_same_physical_time
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) :
    let U:=fun i:Fin k=>knSignedOpenRadial (-(B.width i)) (B.width i)
    let K:=fun i:Fin k=>MPActualSignedCollar (B.width i)
    let e:=B.transitions P
    let φ:=P.mpActualOriginalNativeGluedStationaryFlow B
    let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
    let _ : ∀i:Fin k,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
    IsManifold STModel ∞ (Space e)→∀(J:P.actualMPExteriorOpen→E≃L[ℝ]E),
      (∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)→
      let T:=fun x:Space e=>velocity (fun t=>φ.eval t x) 0
      Generates φ T∧∀x:P.actualMPExteriorOpen,T (exteriorIncl e x)=J x (eAxis 0) := by
  intro U K e φ
  let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
  let _ : ∀i:Fin k,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  change IsManifold STModel ∞ (Space e)→∀(J:P.actualMPExteriorOpen→E≃L[ℝ]E),_
  intro M J DJ T
  let _ : IsManifold STModel ∞ (Space e):=M
  have S:ContMDiff (RModel.prod STModel) STModel ∞ (fun z:ℝ×Space e=>φ.eval z.1 z.2):=
    P.mp_actual_original_native_glued_flow_is_jointly_smooth B
  refine ⟨actual_original_joint_smooth_flow_generates_its_same_initial_velocity φ S,?_⟩
  have fd (x:P.actualMPExteriorOpen):MDifferentiableAt STModel STModel (exteriorIncl e) x:=
    (original_installed_actual_smooth_inclusion_and_local_inverse («E»:=E) (exteriorIncl e)
      (original_exterior_openEmbedding e) x (Or.inl ⟨x,rfl⟩)).1.mdifferentiableAt (by simp)
  have dA (x:P.actualMPExteriorOpen):
      MDifferentiableAt RModel STModel (fun t:ℝ=>P.mpActualNativeCartesianTimeTranslation t x) 0 := by
    have Q : ContMDiff RModel STModel ∞ (fun t:ℝ=>P.mpActualNativeCartesianTimeTranslation t x):=
      P.mp_actual_original_Cartesian_time_shift_is_jointly_smooth.comp (contMDiff_id.prodMk contMDiff_const)
    exact Q.contMDiffAt.mdifferentiableAt (by simp)
  have a₀ (x:P.actualMPExteriorOpen):P.mpActualNativeCartesianTimeTranslation 0 x=x:=by
    apply Subtype.ext
    change (0:ℝ) • eAxis 0+x.val=x.val
    rw [zero_smul,zero_add]
  intro x
  have R := original_actual_flow_intertwining_pushes_same_time_generator
    (exteriorIncl e) fd P.mpActualNativeCartesianTimeTranslation φ.eval dA a₀ (fun _ _=>rfl) J DJ x
  exact R.trans (congrArg (fun z:E=>J x z) (P.mp_actual_native_cartesian_true_time_generator_is_exact_e0 x))

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_native_cartesian_true_time_generator_is_exact_e0
#print axioms EMClassification.MPCenters.mp_actual_original_glued_generator_reads_native_same_physical_time
