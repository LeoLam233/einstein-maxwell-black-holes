import integration_tod3.RestActualParallelGeodesicConserved
import integration_tod3.RestActualWrittenFoliationProducer
import integration_tod3.RestActualOriginalGraphTimeShear

/-! The original adapted chart reads the physical spatial speed
of a geodesic from its conserved affine time component and true
energy. This estimate uses the same induced block and the actual
stationary shift; it imposes no causal restriction. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem rest_mass_actual_written_spatial_lift_right_on_time_zero
    (v : SpaceTimeModel) (v0 : v 0=0) :
    restSpatialToSpaceTime (restActualGraphProjection v)=v := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j=>?_ ) i
  · exact v0.symm
  · exact rest_actual_graph_projection_reads v j

theorem rest_mass_actual_parallel_unit_lapse_spatial_speed
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U)
    (z v : SpaceTimeModel) (hz : z∈U) (N1 : W.lapse z=1)
    (m L : ℝ) (m0 : 0<m)
    (h : ∀ d : SpaceModel,m*‖d‖^2≤endMatrixPair (restMassPhysicalSpatialBlock W.metric z) d d)
    (shift : ‖restActualGraphProjection (eAxis 0-W.normal z)‖≤L) :
    ‖restActualGraphProjection v‖≤
      1+(chartB W.metric z v v+(v 0)^2)/m + |v 0| * L := by
  let P := restActualGraphProjection
  let n := W.normal z
  let s := v 0
  let w := v-s • n
  let X := eAxis 0-n
  let B := chartB W.metric z
  have A (u : SpaceTimeModel) : B n u= -(u 0) := by
    have K := rest_mass_foliation_normal_covector_reads_time W.metric W.normal W.lapse z u (W.lower z hz)
    change B n u= -W.lapse z*u 0 at K
    rwa [N1,neg_mul,one_mul] at K
  have Ng : B n n= -1 := W.unit z hz
  have n0 : n 0=1 := by linarith only [A n,Ng]
  have w0 : w 0=0 := by
    change s-s*n 0=0
    rw [n0,mul_one,sub_self]
  have V (a b : SpaceTimeModel) : B a b=B b a := (W.connection z hz).symm a b
  have wat : B n w=0 := by rw [A,w0,neg_zero]
  have E : B w w=B v v+s^2 := by
    calc
      B w w=B w v := by
        change B w (v-s • n)=_
        rw [map_sub,map_smul,V w n,wat,smul_zero,sub_zero]
      _=B v v+s^2 := by
        rw [V w v]
        change B v (v-s • n)=_
        rw [map_sub,map_smul,V v n,A v,smul_eq_mul]
        ring
  have F := h (P w)
  rw [←rest_mass_actual_spatial_lift_pair_only_true_spatial_block,
    rest_mass_actual_written_spatial_lift_right_on_time_zero w w0,E] at F
  have d : ‖P w‖^2≤(B v v+s^2)/m := (le_div_iff₀ m0).mpr (by convert F using 1; ring)
  have ww : ‖P w‖≤1+(B v v+s^2)/m := by
    nlinarith only [d,sq_nonneg (‖P w‖-1/2)]
  have Z : P v=P w-s • P X := by
    unfold w X
    rw [map_sub,map_smul,map_sub]
    rw [show P (eAxis 0)=0 from rest_actual_graph_projection_axis0,zero_sub,smul_neg,sub_neg_eq_add,
      sub_add_cancel]
  rw [Z]
  calc
    _≤‖P w‖+‖s • P X‖ := norm_sub_le _ _
    _=‖P w‖ + |s| * ‖P X‖ := by rw [norm_smul,Real.norm_eq_abs]
    _≤1+(B v v+s^2)/m + |s| * L :=
      add_le_add ww (mul_le_mul_of_nonneg_left shift (abs_nonneg _))

#print axioms rest_mass_actual_written_spatial_lift_right_on_time_zero
#print axioms rest_mass_actual_parallel_unit_lapse_spatial_speed
end
end EMClassification.Tod3.RestHarmonic
