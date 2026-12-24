import integration_tod3.SpinActualNativeGreenIntegral
import integration_tod3.SpinActualWeakDerivative

/-! Test the original smooth height only inside its genuine chart.
Multiplying the original written height by the compact test is
smooth after zero outside support, even when the original written
height itself has no smooth extension through the chart boundary. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section

theorem actualFilling_native_local_smooth_weak_derivative
    (W : Opens SpaceModel) (u : SpaceModel→ℝ) (U : ContDiffOn ℝ ∞ u W)
    (v : SpaceModel) :
    TestedWeakDerivative (volume : Measure SpaceModel) W v u (chartDirectional v u) := by
  intro p hp
  let J := fun x=>p x*u x
  have s : tsupport J⊆tsupport p := tsupport_mul_subset_left
  have K := hp.2.1.of_isClosed_subset (isClosed_tsupport _) s
  have C : ContDiff ℝ ∞ J := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases h : x∈W
    · exact (hp.1.contDiffAt).mul (U.contDiffAt (W.isOpen.mem_nhds h))
    · have B : x∉tsupport p := fun h'=>h (hp.2.2 h')
      have E : J=ᶠ[𝓝 x] fun _=>0 := by
        filter_upwards [(isClosed_tsupport p).isOpen_compl.eventually_mem B] with y hy
        change p y*u y=0
        rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq E
  have E : chartDirectional v J=(fun x=>chartDirectional v p x*u x+p x*chartDirectional v u x) := by
    funext x
    by_cases h : x∈W
    · have ud := (U.contDiffAt (W.isOpen.mem_nhds h)).differentiableAt (by simp)
      have pd := hp.1.differentiable (by simp) x
      change fderiv ℝ (p*u) x v=_
      rw [fderiv_mul pd ud]
      simp only [chartDirectional,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
      ring
    · have pv : chartDirectional v p x=0 := image_eq_zero_of_notMem_tsupport
        (fun z=>h ((hp.directional v).2.2 z))
      have pz : p x=0 := image_eq_zero_of_notMem_tsupport (fun z=>h (hp.2.2 z))
      have jz : chartDirectional v J x=0 := image_eq_zero_of_notMem_tsupport
         (fun z=>h (hp.2.2 (s (tsupport_fderiv_apply_subset ℝ v z))))
      simp only [pv,pz,jz,zero_mul,add_zero]
  have uI : LocallyIntegrableOn u W volume := U.continuousOn.locallyIntegrableOn W.isOpen.measurableSet
  have dC : ContinuousOn (chartDirectional v u) W :=
    ((U.fderiv_of_isOpen W.isOpen (m:=0) (by simp)).continuousOn.clm_apply continuousOn_const)
  have dI : LocallyIntegrableOn (chartDirectional v u) W volume :=
    dC.locallyIntegrableOn W.isOpen.measurableSet
  have JI := actual_native_compact_directional_integral_zero J (C.of_le (by simp)) K v
  change (∫ x,chartDirectional v J x)=0 at JI
  rw [E,integral_add ((hp.directional v).integrable_mul uI) (hp.integrable_mul dI),add_comm] at JI
  exact eq_neg_of_add_eq_zero_left JI

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_local_smooth_weak_derivative
