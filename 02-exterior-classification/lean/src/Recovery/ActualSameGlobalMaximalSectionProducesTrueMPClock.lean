import integration_tod3.RecoveryActualWholeStaticMPCoordinatesFromSpinDevelopedPunctures
import integration_tod3.RestActualOriginalTruncatedSpinCore

/-! C30R fixes τ=0 on its actual global maximal graph. Its graph
height in the original product supplies the entire spatial clock
shift; no primitive or independently normalized offset is assumed.
In the constructed chart all translates of that very section
therefore have the stated native developed labels. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_original_global_section_fixes_the_entire_MP_clock
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (p : NNReal) (p1:p<1) (lip:LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement D.u))
    {k:ℕ} (P:MPCenters k) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (es:e.source=univ) (et:e.target=(range P.mpActualEuclideanCenter)ᶜ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sectionRead:∀q,H.actualOrbitProjection (σ q)=q) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ContMDiff CutModel STModel ∞ σ →
    NormalizesAtEnd H D.a⁻¹ ∧ ∃C:ChartDiffeo H.outside (MPregion P),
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
  have targ (z:SpaceTimeModel) : restActualGraphProjection z∈e.target ↔ z∈MPregion P := by
    rw [et];exact actual_recovery_spacetime_native_and_punctured_Green_regions_are_identical P z
  obtain ⟨C,prod,_,line⟩:=actual_recovery_true_global_MP_coordinates_from_one_developed_orbit_and_clock H τ D P D.a⁻¹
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

#print axioms actual_recovery_original_global_section_fixes_the_entire_MP_clock
end
end EMClassification.Tod3.Recovery