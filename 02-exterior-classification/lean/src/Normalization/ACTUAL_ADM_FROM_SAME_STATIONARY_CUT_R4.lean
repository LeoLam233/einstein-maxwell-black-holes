import TOD2_NORM_ACTUAL_ADM_ISOTROPIC_FAR_SPHERE_R5
import integration_tod3.RestActualOriginalCriticalMass

/-! The genuine spatial metric in the same normalized physical chart.
The sphere integral is well-defined on the original tail, by matching
its actual first derivative to the filled function only where they agree. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4 Tod3.RestHarmonic Tod3.RestNewton
open scoped BigOperators Topology ContDiff
noncomputable section
set_option autoImplicit false

def normActualMetricOnRestCut {V:Set SpaceTimeModel} (C:RestActualStationaryChart V)
    (τ:ℝ) (x:SpaceModel) : Matrix Ix3 Ix3 ℝ :=
  fun i j=>C.metric (restTimeWrittenSlice τ x) i.succ j.succ

theorem norm_actual_rest_cut_PrimaryDerivative
    {V:Set SpaceTimeModel} (C:RestActualStationaryChart V) (τ:ℝ) (x:SpaceModel)
    (X:restTimeWrittenSlice τ x∈V) (k i j:Ix3) :
    fderiv ℝ (fun y=>normActualMetricOnRestCut C τ y i j) x (endUnitAxis k)=
      graphDir (endUnitAxis k) (C.state τ (Sum.inl (i.succ,j.succ))) x := by
  let h := fun z=>C.metric z i.succ j.succ
  have D : DifferentiableAt ℝ h (restTimeWrittenSlice τ x) :=
    ((C.metricSmooth i.succ j.succ _ X).contDiffAt (C.isOpen.mem_nhds X)).differentiableAt (by simp)
  have P := rest_actual_on_same_slice_spatial_derivative h τ x D k
  have Q := rest_actual_cut_field_same_spatial_derivative h
    (C.state τ (Sum.inl (i.succ,j.succ))) (originalRestFlatMetric i.succ j.succ) τ x
    D (Filter.EventuallyEq.rfl) k
  exact P.trans Q.symm

theorem norm_actual_original_ADM_sphere_integrable
    {V:Set SpaceTimeModel} {C:RestActualStationaryChart V} {τ S:ℝ}
    (L:RestActualCriticalPhysicalData C τ S)
    (tail:∀ x:SpaceModel,S < ‖x‖ → restTimeWrittenSlice τ x∈V)
    (r:ℝ) (rr:2*L.radius<r) :
    Integrable (normOriginalADMNormalFlux (normOriginalADMJet (normActualMetricOnRestCut C τ) r))
      (volume : Measure SpaceModel).toSphere := by
  let W (i j:Ix3) := L.filled (Sum.inl (i.succ,j.succ))
  let μ := (volume : Measure SpaceModel).toSphere
  let A (n:NormADMUnitSphere) := r • n.val
  have Rp : 0<r := (by linarith only [L.radius_pos] : 0<2*L.radius).trans rr
  have Sd : S<r := L.radius_gt_original.trans (by linarith only [rr,L.radius_pos])
  have len (n:NormADMUnitSphere) : ‖A n‖=r := by
    have U : ‖n.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using n.property
    simp only [A,norm_smul,Real.norm_eq_abs,abs_of_pos Rp,U,mul_one]
  have eq (n:NormADMUnitSphere) (k i j:Ix3) :
      normOriginalADMJet (normActualMetricOnRestCut C τ) r n k i j=
        r^2*graphDir (endUnitAxis k) (W i j) (A n) := by
    have T := norm_actual_rest_cut_PrimaryDerivative C τ (A n) (tail _ (by rwa [len])) k i j
    have F := (rest_actual_filled_tail_same_zeroth_first L.radius L.radius_pos
      (C.state τ (Sum.inl (i.succ,j.succ))) (A n) (by rwa [len])).2 k
    exact congrArg (fun q:ℝ=>r^2*q) (T.trans F.symm)
  have jet (k i j:Ix3) : Continuous (fun n:NormADMUnitSphere=>
      r^2*graphDir (endUnitAxis k) (W i j) (A n)) := by
    have D : ContDiff ℝ ∞ (W i j) := (L.initial (Sum.inl (i.succ,j.succ))).2.2.1
    have T := (D.continuous_fderiv (by simp)).clm_apply
      (continuous_const : Continuous fun _ : SpaceModel=>endUnitAxis k)
    have AC : Continuous A := by
      change Continuous (fun n:NormADMUnitSphere=>r • n.val)
      exact (continuous_const : Continuous (fun _ : NormADMUnitSphere=>r)).smul
        (continuous_subtype_val : Continuous (Subtype.val : NormADMUnitSphere→SpaceModel))
    exact continuous_const.mul (T.comp AC)
  have Q (k i j:Ix3) : Continuous (fun n:NormADMUnitSphere=>
      normOriginalADMJet (normActualMetricOnRestCut C τ) r n k i j) := by
    simp_rw [eq]
    exact jet k i j
  let Lx (i:Ix3) : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  have F : Continuous (normOriginalADMNormalFlux (normOriginalADMJet (normActualMetricOnRestCut C τ) r)) := by
    unfold normOriginalADMNormalFlux
    exact continuous_finsetSum _ (fun i _=>((Lx i).continuous.comp continuous_subtype_val).mul
      (continuous_finsetSum _ (fun j _=>(Q j i j).sub (Q i j j))))
  change Integrable _ μ
  let _ : CompactSpace NormADMUnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact F.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)

end
end EMClassification
#print axioms EMClassification.norm_actual_rest_cut_PrimaryDerivative
#print axioms EMClassification.norm_actual_original_ADM_sphere_integrable
