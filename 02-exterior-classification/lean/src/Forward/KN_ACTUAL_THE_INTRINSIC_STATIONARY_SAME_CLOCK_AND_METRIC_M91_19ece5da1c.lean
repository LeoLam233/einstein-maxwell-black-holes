import TOD2_FORWARD_KN_ACTUAL_ONE_INTRINSIC_RANK_PULL_OF_THE_ORIGINAL_METRIC_AND_THE_SAME_SECTION_CLOCK_READS_THE_WHOLE_TRANSFORMED_METRIC_IN_FOUR_REAL_DIRECTIONAL_COLUMNS_M82
import integration_tod3.RecoveryActualSZeroStationaryInverse
namespace EMClassification.Tod3.Recovery
open Tod4 SpinClifford RestHarmonic StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_rank_fixed_by_the_old_metric_and_true_section_clock_reads_any_covariant_two_tensor_not_only_the_metric_in_the_same_four_adapted_columns
    (g B:ChartBilinear) (L:E→L[ℝ]E) (T:E) (dt:E→L[ℝ]ℝ) (d:ℝ) (dz:d≠0)
    (time:L (eAxis 0)=T) (clock:∀i,dt (L (eAxis i))=stationTime i) (i j:Ix4):
    let gn:FourMatrix:=fun a b=>g (L (eAxis a)) (L (eAxis b))
    let bn:FourMatrix:=fun a b=>B (L (eAxis a)) (L (eAxis b))
    let wn:=knActualPrimitiveOfSameSectionClock gn d stationTime
    let jn:=actualRankA stationTime wn d
    let w:=knActualOriginalSectionPrimitiveCLM g T dt d
    let A:=knActualOriginalSectionRankCLM T w d
    B (A (L (eAxis i))) (A (L (eAxis j)))=(jn.transpose*bn*jn) i j:=by
  intro gn bn wn jn w A
  have pw(k:Ix4):w (L (eAxis k))=wn k:=by
    change -(d/(1+g T T))*g T (L (eAxis k))+(1-d/(1+g T T))*dt (L (eAxis k))=_
    rw [clock,←time];rfl
  have col(k:Ix4):A (L (eAxis k))=L (eAxis k)+(wn k/d) • L (eAxis 0):=by
    change L (eAxis k)+(d⁻¹*w (L (eAxis k))) • T=_
    rw [pw,time,div_eq_mul_inv,mul_comm]
  have expansion:=kn_actual_the_native_stationary_rank_metric_expands_in_its_own_four_real_mixed_rows bn wn d i j
  change d*((jn.transpose*bn*jn) i j)=d*(bn i j+(wn i/d)*bn 0 j+(bn i 0+(wn i/d)*bn 0 0)*(wn j/d)) at expansion
  rw [mul_left_cancel₀ dz expansion,col,col]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  change bn i j+(wn i/d)*bn 0 j+(wn j/d)*(bn i 0+(wn i/d)*bn 0 0)=_
  ring

def knActualBilinearComplexRankReal (B C:ChartBilinear) (A:E→L[ℝ]E) (c:ℂ):ChartBilinear:=
  c.re • B.bilinearComp A A-c.im • C.bilinearComp A A
def knActualBilinearComplexRankImag (B C:ChartBilinear) (A:E→L[ℝ]E) (c:ℂ):ChartBilinear:=
  c.im • B.bilinearComp A A+c.re • C.bilinearComp A A

theorem kn_actual_same_rank_and_complex_weight_on_two_actual_physical_fields_are_their_true_complex_matrix_pull_on_every_one_of_the_four_real_native_tangent_columns
    (g B C:ChartBilinear) (L:E→L[ℝ]E) (T:E) (dt:E→L[ℝ]ℝ) (d:ℝ) (dz:d≠0)
    (time:L (eAxis 0)=T) (clock:∀i,dt (L (eAxis i))=stationTime i) (c:ℂ):
    let gm:FourMatrix:=fun a b=>g (L (eAxis a)) (L (eAxis b))
    let h:Two:=fun i j=>Complex.mk (B (L (eAxis i)) (L (eAxis j))) (C (L (eAxis i)) (L (eAxis j)))
    let jn:=actualRankA stationTime (knActualPrimitiveOfSameSectionClock gm d stationTime) d
    let A:=knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM g T dt d) d
    (fun i j=>Complex.mk (knActualBilinearComplexRankReal B C A c (L (eAxis i)) (L (eAxis j)))
      (knActualBilinearComplexRankImag B C A c (L (eAxis i)) (L (eAxis j))))=
        scaleForm c (realFrameComplexPull jn h):=by
  intro gm h jn A
  funext i j
  have r:=kn_actual_the_rank_fixed_by_the_old_metric_and_true_section_clock_reads_any_covariant_two_tensor_not_only_the_metric_in_the_same_four_adapted_columns g B L T dt d dz time clock i j
  have b:=kn_actual_the_rank_fixed_by_the_old_metric_and_true_section_clock_reads_any_covariant_two_tensor_not_only_the_metric_in_the_same_four_adapted_columns g C L T dt d dz time clock i j
  have nr:(realFrameComplexPull jn h i j).re=B (A (L (eAxis i))) (A (L (eAxis j))):=(actual_rank_complex_as_real_Pull jn h i j).trans r.symm
  have ni:(realFrameComplexPull jn h i j).im=C (A (L (eAxis i))) (A (L (eAxis j))):=(actual_rank_complex_as_imag_Pull jn h i j).trans b.symm
  apply Complex.ext
  · change c.re*B (A (L (eAxis i))) (A (L (eAxis j)))-c.im*C (A (L (eAxis i))) (A (L (eAxis j)))=(c*realFrameComplexPull jn h i j).re
    rw [Complex.mul_re,nr,ni]
  · change c.im*B (A (L (eAxis i))) (A (L (eAxis j)))+c.re*C (A (L (eAxis i))) (A (L (eAxis j)))=(c*realFrameComplexPull jn h i j).im
    rw [Complex.mul_im,ni,nr,add_comm]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_same_rank_and_complex_weight_on_two_actual_physical_fields_are_their_true_complex_matrix_pull_on_every_one_of_the_four_real_native_tangent_columns
