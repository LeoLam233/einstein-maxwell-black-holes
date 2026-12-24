import TOD2_FORWARD_KN_ACTUAL_TRUE_STATIONARY_PRODUCTS_INTO_ANY_OPEN_NATIVE_EXTERIOR_PRESERVE_THE_ORIGINAL_FLOW_LINE_M25
import integration_tod3.RecoveryActualSameGlobalMaximalSectionProducesTrueMPClock
import integration_tod3.RestActualOriginalTruncatedSpinCore

/-! The actual original global section fixes one true Killing clock in any complete native exterior, including the round-cone KN Cartesian domain. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_one_original_section_selects_its_whole_clock_on_the_same_physical_exterior
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (p : NNReal) (p1:p<1) (lip:LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement D.u))
    (O:Set SpaceTimeModel) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (es:e.source=univ) (targ:∀ z:SpaceTimeModel,restActualGraphProjection z∈e.target ↔ z∈O)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sectionRead:∀q,H.actualOrbitProjection (σ q)=q) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ContMDiff CutModel STModel ∞ σ →
    NormalizesAtEnd H D.a⁻¹ ∧ ∃C:ChartDiffeo H.outside O,
      (∀q,C.toFun (σ q).val=restTimeWrittenSlice 0 (e q)) ∧
      (∀q t,C.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (e q)) ∧
      (∀x∈H.outside,mfderiv STModel STModel C.toFun x (D.a⁻¹ • H.T x)=eAxis 0) ∧
      ∀x∈H.outside,∀t,C.toFun (H.flow.eval t x)=C.toFun x+(t/D.a⁻¹) • eAxis 0 := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro ef ei ss
  let h := fun q=>(D.product.symm (σ q)).1
  let κ := fun y:SpaceModel=> -D.a*h (e.symm y)
  have hC : ContMDiff CutModel RModel ∞ h := contMDiff_fst.comp (D.productInverseSmooth.comp ss)
  have wC : ContMDiffOn NativeSpaceModel RModel ∞ (h ∘ e.symm) e.target :=
    hC.comp_contMDiffOn ei
  have kC : ContDiffOn ℝ ∞ κ e.target := contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp wC)
  obtain ⟨C,prod,_,line⟩:=kn_actual_one_true_stationary_product_and_one_orbit_chart_write_the_whole_open_original_exterior H τ D O D.a⁻¹
    (inv_pos.mpr D.a0) e es targ κ kC ef ei
  have sec (q:OrbitSpace H.flow H.outside) : D.product (h q,q)=σ q := by
    have b:=D.orbit (D.product.symm (σ q)).1 (D.product.symm (σ q)).2
    rw [Prod.mk.eta,D.product.apply_symm_apply,sectionRead] at b
    have qx : (h q,q)=D.product.symm (σ q) := Prod.ext rfl b
    rw [qx,D.product.apply_symm_apply]
  have ck (q:OrbitSpace H.flow H.outside) : C.toFun (σ q).val=restTimeWrittenSlice 0 (e q) := by
    have r:=prod (h q) q
    rw [sec] at r
    unfold κ at r
    rw [e.left_inv (es.symm ▸ mem_univ q),inv_inv] at r
    simpa only [neg_mul,add_neg_cancel] using r
  refine ⟨actual_recovery_original_ADM_chart_produces_normalizesAtEnd_on_all_raw_spheres H τ D p p1 lip,
    C,ck,?_,actual_recovery_smooth_constructed_stationary_chart_sends_true_generator H C D.a⁻¹ (inv_pos.mpr D.a0) line,line⟩
  intro q t
  rw [line (σ q).val (σ q).property t,ck]
  rw [rest_mass_actual_written_time_translate_axis_exact,zero_add,div_eq_mul_inv,inv_inv,mul_comm t D.a]

#print axioms kn_actual_one_original_section_selects_its_whole_clock_on_the_same_physical_exterior
end
end EMClassification.Tod3.Recovery