import TOD4_GRAPH_ACTUAL_OUTER_BALL_RAY_FIRST_VARIATION_R6
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Almost every true segment from an arbitrary prescribed x
reads the full Cartesian weak derivative. The bad set is pulled
back by the actual affine Haar map, not by a fictitious polar
measure depending on differentiability at x. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

theorem actualOuterHeight_actual_affine_ray_preserves_Haar_null_preimages
    (x : SpaceModel) (t : ℝ) (T : 0<t)
    (N : Set SpaceModel) (Nm : MeasurableSet N) (N0 : (volume : Measure SpaceModel) N=0) :
    (volume : Measure SpaceModel) (actualOuterHeightRayMap x t ⁻¹' N)=0 := by
  let V := (fun z : SpaceModel=>x+z) ⁻¹' N
  have left : MeasurePreserving (fun z : SpaceModel=>x+z)
      (volume : Measure SpaceModel) volume :=
    measurePreserving_add_left (volume : Measure SpaceModel) x
  have Vm : MeasurableSet V := left.measurable Nm
  have V0 : (volume : Measure SpaceModel) V=0 := (left.measure_preimage Nm.nullMeasurableSet).trans N0
  let O := (fun z : SpaceModel=>t • z) ⁻¹' V
  have O0 : (volume : Measure SpaceModel) O=0 := by
    change volume ((fun z : SpaceModel=>t • z)⁻¹' V)=0
    rw [Measure.addHaar_preimage_smul volume T.ne',V0,mul_zero]
  have fm : Measurable (fun z : SpaceModel=>t • z) := by
    have HC : Continuous (fun _ : SpaceModel=>t) := continuous_const
    have IC : Continuous (fun z : SpaceModel=>z) := continuous_id
    have TC : Continuous (fun z : SpaceModel=>t • z) := HC.smul IC
    exact TC.measurable
  have Om : MeasurableSet O := fm Vm
  have right : MeasurePreserving (fun z : SpaceModel=>z-x)
      (volume : Measure SpaceModel) volume := by
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure SpaceModel) (-x))
  change (volume : Measure SpaceModel) ((fun z : SpaceModel=>z-x)⁻¹' O)=0
  exact (right.measure_preimage Om.nullMeasurableSet).trans O0

theorem actualOuterHeight_almost_every_true_ray_reads_same_cartesian_differential
    (x : SpaceModel) (w : SpaceModel→ℝ) {L : NNReal} (W : LipschitzWith L w) :
    ∀ᵐ y ∂(volume : Measure SpaceModel),∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc 0 1)),
      HasDerivAt (fun s=>w (actualOuterHeightRayMap x s y))
        (fderiv ℝ w (actualOuterHeightRayMap x t y) (y-x)) t := by
  let μ := (volume : Measure SpaceModel)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let N := {z | ¬DifferentiableAt ℝ w z}
  have N0 : μ N=0 := ae_iff.mp (W.ae_differentiableAt_of_real (μ:=μ))
  have Nm : MeasurableSet N := (measurableSet_of_differentiableAt ℝ w).compl
  have each (t : ℝ) (T : 0<t) : ∀ᵐ y ∂μ,DifferentiableAt ℝ w (actualOuterHeightRayMap x t y) :=
    ae_iff.mpr (actualOuterHeight_actual_affine_ray_preserves_Haar_null_preimages x t T N Nm N0)
  have JM : Measurable (fun p : ℝ×SpaceModel=>actualOuterHeightRayMap x p.1 p.2) := by
    unfold actualOuterHeightRayMap
    exact measurable_const.add (measurable_fst.smul (measurable_snd.sub measurable_const))
  have Di : MeasurableSet {p : ℝ×SpaceModel |
      DifferentiableAt ℝ w (actualOuterHeightRayMap x p.1 p.2)} :=
    JM (measurableSet_of_differentiableAt ℝ w)
  have H : ∀ᵐ p ∂(ν.prod μ),DifferentiableAt ℝ w (actualOuterHeightRayMap x p.1 p.2) := by
    apply (Measure.ae_prod_iff_ae_ae Di).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t T
    exact each t T.1
  have HH : ∀ᵐ p ∂(μ.prod ν),DifferentiableAt ℝ w (actualOuterHeightRayMap x p.2 p.1) :=
    (Measure.measurePreserving_swap (μ:=μ) (ν:=ν)).quasiMeasurePreserving.ae H
  have Dii : MeasurableSet {p : SpaceModel×ℝ | DifferentiableAt ℝ w (actualOuterHeightRayMap x p.2 p.1)} :=
    (JM.comp (measurable_snd.prodMk measurable_fst)) (measurableSet_of_differentiableAt ℝ w)
  filter_upwards [(Measure.ae_prod_iff_ae_ae Dii).mp HH] with y Y
  filter_upwards [Y] with t T
  exact actualOuterHeight_same_graph_segment_actual_derivative w x y t T

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuterHeight_actual_affine_ray_preserves_Haar_null_preimages
#print axioms EMClassification.Tod4.actualOuterHeight_almost_every_true_ray_reads_same_cartesian_differential
