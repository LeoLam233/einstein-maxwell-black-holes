import integration_tod3.RestActualFoliationVolume
import integration_tod3.RestActualHarmonicOrbitShiftExact

/-! In the adapted chart a spacelike original section produces
its lapse and future unit normal from the exact inverse metric.
The covector −N dt and normalization are outputs of that
construction rather than free input functions. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

def restMassTrueGraphLapse (G : Cov2) (z : SpaceTimeModel) : ℝ :=
  (Real.sqrt (-((G z)⁻¹ 0 0)))⁻¹

def restMassTrueGraphNormal (G : Cov2) (z : SpaceTimeModel) : SpaceTimeModel :=
  ∑ i : Ix4,(-restMassTrueGraphLapse G z*((G z)⁻¹ i 0)) • eAxis i

theorem rest_mass_true_graph_inverse_time_negative
    (G : Cov2) (z : SpaceTimeModel) (hL : (G z).det<0)
    (H : 0<(restMassPhysicalSpatialBlock G z).det) :
    (G z)⁻¹ 0 0<0 := by
  have E : (G z)⁻¹ 0 0=((G z).det)⁻¹*(restMassPhysicalSpatialBlock G z).det := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
    change ((G z).det)⁻¹*(G z).adjugate 0 0=_
    rw [Matrix.adjugate_apply,rest_mass_ADM_spatial_minor_reads_same_matrix]
    rfl
  rw [E]
  exact mul_neg_of_neg_of_pos (by rw [←one_div]; exact div_neg_of_pos_of_neg one_pos hL) H

theorem rest_mass_true_graph_normal_really_future_and_unit
    (G : Cov2) (z : SpaceTimeModel) (M : MetricConnectionAt G z)
    (hL : (G z).det<0) (H : 0<(restMassPhysicalSpatialBlock G z).det) :
    let N := restMassTrueGraphLapse G
    let n := restMassTrueGraphNormal G
    0<N z ∧ 0<n z 0 ∧ chartB G z (n z) (n z)= -1 ∧
      ∀ i : Ix4,writtenKillingOne G n z i=if i=0 then -N z else 0 := by
  let N := restMassTrueGraphLapse G
  let n := restMassTrueGraphNormal G
  let Q := (G z)⁻¹
  let s := Real.sqrt (-(Q 0 0))
  have Qlt : Q 0 0<0 := rest_mass_true_graph_inverse_time_negative G z hL H
  have s0 : 0<s := Real.sqrt_pos_of_pos (neg_pos.mpr Qlt)
  have N0 : 0<N z := inv_pos.mpr s0
  have q0 : Q 0 0= -s^2 := by unfold s; rw [Real.sq_sqrt (neg_nonneg.mpr Qlt.le),neg_neg]
  have n0 : n z 0=s := by
    unfold n restMassTrueGraphNormal
    change (axisRead 0) (∑ i : Ix4,(-N z*Q i 0) • eAxis i)=_
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    rw [Finset.sum_eq_single 0]
    · change -s⁻¹*Q 0 0*(axisRead 0 (eAxis 0))=s
      have L : axisRead 0 (eAxis 0)=1 := rfl
      rw [L,mul_one,q0]
      field_simp [s0.ne']
    · intro i _ hi
      have L : axisRead 0 (eAxis i)=0 := by
        change (if (0:Ix4)=i then (1:ℝ) else 0)=_
        rw [ite_eq_right (Ne.symm hi)]
      rw [L,mul_zero]
    · simp
  have inv : G z*Q=1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hL.ne)
  have lower (i : Ix4) : writtenKillingOne G n z i=if i=0 then -N z else 0 := by
    let E := (ContinuousLinearMap.apply ℝ ℝ (eAxis i)).comp (chartB G z)
    change E (∑ j : Ix4,(-N z*Q j 0) • eAxis j)=_
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    have F (j : Ix4) : E (eAxis j)=G z i j := by
      change chartB G z (eAxis j) (eAxis i)=_
      rw [M.symm,chartB_axes]
    simp_rw [F]
    have E (j : Ix4) : (-N z*Q j 0)*G z i j= -N z*(G z i j*Q j 0) := by ring
    simp_rw [E,←Finset.mul_sum]
    change -N z*(G z*Q) i 0=_
    rw [inv,Matrix.one_apply]
    by_cases h : i=0
    · rw [ite_eq_left h,ite_eq_left h,mul_one]
    · rw [ite_eq_right h,ite_eq_right h,mul_zero]
  refine ⟨N0,by rw [n0]; exact s0,?_,lower⟩
  rw [rest_mass_foliation_normal_covector_reads_time G n N z (n z) lower,n0]
  change -s⁻¹*s= -1
  field_simp [s0.ne']

theorem rest_mass_true_graph_lapse_and_normal_smooth
    (G : Cov2) (U : Set SpaceTimeModel) (Gsm : ∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) U)
    (L : ∀ y∈U,(G y).det<0) (H : ∀ y∈U,0<(restMassPhysicalSpatialBlock G y).det) :
    ContDiffOn ℝ ∞ (restMassTrueGraphLapse G) U ∧ ContDiffOn ℝ ∞ (restMassTrueGraphNormal G) U := by
  have Q (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>(G z)⁻¹ i j) U :=
    actualMatrix_inverse_coefficient_contDiffOn U G Gsm (fun y hy=>(L y hy).ne) i j
  have P (z : SpaceTimeModel) (hz : z∈U) : 0< -((G z)⁻¹ 0 0) :=
    neg_pos.mpr (rest_mass_true_graph_inverse_time_negative G z (L z hz) (H z hz))
  have J : ContDiffOn ℝ ∞ (restMassTrueGraphLapse G) U :=
    ((Q 0 0).neg.sqrt (fun z hz=>(P z hz).ne')).inv (fun z hz=>(Real.sqrt_pos.mpr (P z hz)).ne')
  refine ⟨J,?_⟩
  unfold restMassTrueGraphNormal
  exact ContDiffOn.sum (fun i _=>((J.neg.mul (Q i 0)).smul contDiffOn_const))

#print axioms rest_mass_true_graph_inverse_time_negative
#print axioms rest_mass_true_graph_normal_really_future_and_unit
#print axioms rest_mass_true_graph_lapse_and_normal_smooth
end
end EMClassification.Tod3.RestHarmonic
