import TOD4_GRAPH_ACTUAL_ADAPTED_SYMBOL_INDUCED_INVERSE_R4
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Matrix.Normed

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix Metric
open scoped Topology BigOperators Matrix.Norms.Elementwise
noncomputable section

abbrev C30RTod5AnnulusTensor := Matrix Ix4 Ix4 ℝ

/-- The determinant and the actual spatial principal minor are open
strict tests for the original inverse clock slot. This permits a
common radius for the entire compact family of true scaled model
angles and continuation parameters, not a threshold depending on
a chosen angle, parameter or fiber event. -/
theorem c30rTod5_compact_true_scaled_end_models_give_one_uniform_temporal_annular_entrance
    {B : Type*} [TopologicalSpace B] (K : Set B) (KC : IsCompact K)
    (model : B→C30RTod5AnnulusTensor) (modelC : ContinuousOn model K)
    (physical : ∀ p∈K,(model p).det<0 ∧ ((model p)⁻¹) 0 0<0) :
    ∃ ε>0,∀ p∈K,∀ G : C30RTod5AnnulusTensor,dist G (model p)<ε→
      G.det<0 ∧ (G⁻¹) 0 0<0 := by
  let A : C30RTod5AnnulusTensor→Matrix Ix3 Ix3 ℝ := actualFillingAdaptedSpatialMetric
  have AC : Continuous A := by
    unfold A actualFillingAdaptedSpatialMetric
    fun_prop
  have DC : Continuous (fun G : C30RTod5AnnulusTensor=>G.det) := by fun_prop
  have MC : Continuous (fun G : C30RTod5AnnulusTensor=>(A G).det) := by
    exact (by fun_prop : Continuous (fun g : Matrix Ix3 Ix3 ℝ=>g.det)).comp AC
  let O := (fun G : C30RTod5AnnulusTensor=>G.det) ⁻¹' Iio 0 ∩
    (fun G=>(A G).det) ⁻¹' Ioi 0
  have Oo : IsOpen O := (isOpen_Iio.preimage DC).inter (isOpen_Ioi.preimage MC)
  have src : model '' K⊆O := by
    rintro _ ⟨p,pk,rfl⟩
    obtain ⟨g,ti⟩ := physical p pk
    refine ⟨g,?_⟩
    change 0<(A (model p)).det
    rw [actualFilling_adapted_spatial_det_same_pressure _ (isUnit_iff_ne_zero.mpr g.ne)]
    exact mul_pos_of_neg_of_neg ti g
  obtain ⟨ε,ε0,room⟩ := (KC.image_of_continuousOn modelC).exists_thickening_subset_open Oo src
  refine ⟨ε,ε0,?_⟩
  intro p pk G Gd
  have W : G∈O := room ((ball_subset_thickening (mem_image_of_mem model pk) ε) (mem_ball.mpr Gd))
  have g : G.det<0 := W.1
  have d : 0<(A G).det := W.2
  rw [actualFilling_adapted_spatial_det_same_pressure _ (isUnit_iff_ne_zero.mpr g.ne)] at d
  refine ⟨g,?_⟩
  by_contra! h
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h g.le) d

/-- In the actual rescaled and corotating chart only the genuine
first row need be fixed. All other rows may include physical
radial/angle/time shear, including the small Killing angular drift.
The invariant reciprocal-clock square translates by exactly c². -/
theorem c30rTod5_the_actual_radial_and_angular_scaled_chart_preserves_temporality_with_its_true_time_unit
    (G A J : C30RTod5AnnulusTensor) (c : ℝ) (c0 : c≠0)
    (Gu : IsUnit G.det) (Au : IsUnit A.det) (Ju : IsUnit J.det)
    (eq : A=J.transpose*G*J)
    (time : J 0 0=c) (spatial : ∀ j : Ix3,J 0 j.succ=0) :
    (G⁻¹) 0 0=c^2*(A⁻¹) 0 0 ∧
      ((G⁻¹) 0 0<0 ↔ (A⁻¹) 0 0<0) := by
  have W : J.transpose*G=A*J⁻¹ := by
    calc
      J.transpose*G = (J.transpose*G)*(1:C30RTod5AnnulusTensor) := by rw [Matrix.mul_one]
      _ = (J.transpose*G)*(J*J⁻¹) := by rw [Matrix.mul_nonsing_inv J Ju]
      _ = A*J⁻¹ := by rw [eq]; simp only [Matrix.mul_assoc]
  let D := J*A⁻¹*J.transpose
  have L : D*G=1 := by
    change (J*A⁻¹*J.transpose)*G=1
    rw [Matrix.mul_assoc (J*A⁻¹),W,←Matrix.mul_assoc,Matrix.mul_assoc J,
      Matrix.nonsing_inv_mul A Au,Matrix.mul_one,Matrix.mul_nonsing_inv J Ju]
  have inv : G⁻¹=D := by
    calc
      G⁻¹=(1:C30RTod5AnnulusTensor)*G⁻¹ := by rw [Matrix.one_mul]
      _=(D*G)*G⁻¹ := by rw [L]
      _=D := by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv G Gu,Matrix.mul_one]
  have left (i : Ix4) : (J*A⁻¹) 0 i=c*(A⁻¹) 0 i := by
    rw [Matrix.mul_apply,Fin.sum_univ_succ,time]
    simp only [spatial,zero_mul,Finset.sum_const_zero,add_zero]
  have row : (G⁻¹) 0 0=c^2*(A⁻¹) 0 0 := by
    rw [inv]
    change ((J*A⁻¹)*J.transpose) 0 0=_
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp only [Matrix.transpose_apply,left,time,spatial,mul_zero,Finset.sum_const_zero,add_zero]
    ring
  refine ⟨row,?_⟩
  rw [row]
  constructor
  · intro n
    by_contra! z
    exact (not_lt_of_ge (mul_nonneg (sq_nonneg c) z)) n
  · exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero c0)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_compact_true_scaled_end_models_give_one_uniform_temporal_annular_entrance
#print axioms EMClassification.Tod4.c30rTod5_the_actual_radial_and_angular_scaled_chart_preserves_temporality_with_its_true_time_unit
