import TOD4_GRAPH_FACE_ACTUAL_SAME_INDUCED_METRIC_REFLECTION
import C30RSeatSpin.OriginalPhysicalTheSameSignedFiniteGraphHasItsOwnSmoothClockFreeUnitNormalFromItsOriginalRegularTimelikeAxis

/-! This finite-room scale is recovered from two actual Lorentz
metrics on the same regular timelike axis. Its square ratio is smooth
and even in the simultaneous normal reversal. It produces a signed
Gauss tensor that preserves the genuine reflection without requiring
the scalar Ernst continuation of a different signed room to be even. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 SpinClifford SpinEnd ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6400

theorem the_same_signed_finite_regular_sharp_and_original_metric_reads_give_an_even_smooth_positive_Gauss_scale_and_preserve_the_actual_copied_tensor
    (O : Set SpaceTimeModel) (B : SpaceTimeModel→ChartBilinear) (A : Cov2)
    (T : SpaceTimeModel→SpaceTimeModel) (K : SpaceTimeModel)
    (bs : ContDiffOn ℝ ∞ B O) (ts : ContDiffOn ℝ ∞ T O)
    (as : ∀i j,ContDiffOn ℝ ∞ (fun y=>A y i j) O)
    (turnK : actualFaceReflectLinear K= -K)
    (turnT : ∀z∈O,T (actualFaceReflectLinear z)=actualFaceReflectLinear (T z))
    (turnB : ∀z∈O,∀v w,B (actualFaceReflectLinear z) (actualFaceReflectLinear v) (actualFaceReflectLinear w)=B z v w)
    (turnA : actualGraphFaceMetricPull A=A)
    (timelike : ∀z∈O,B z K K<0 ∧ chartB A z K K<0)
    (safe : ∀z∈O,0<1+B z (T z) (T z)) :
    let q := fun z=>1+B z (T z) (T z)
    let b := fun z=>B z K K-((2+B z (T z) (T z))/(q z)^2)*(B z (T z) K*B z (T z) K)
    let C := fun z=>(chartB A z K K/(q z*b z))^2
    let G : Cov2 := fun z i j=>C z*A z i j
    ContDiffOn ℝ ∞ C O ∧ (∀z∈O,0<C z) ∧
    (∀z∈O,C (actualFaceReflectLinear z)=C z) ∧
    (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O) ∧
    (∀z∈O,actualGraphFaceMetricPull G z=G z) ∧
    ∀z v w,chartB G z v w=C z*chartB A z v w := by
  intro q b C G
  let r := actualFaceReflectLinear
  have qS : ContDiffOn ℝ ∞ q O := contDiffOn_const.add ((bs.clm_apply ts).clm_apply ts)
  have coeffS : ContDiffOn ℝ ∞ (fun z=>(2+B z (T z) (T z))/(q z)^2) O :=
    (contDiffOn_const.add ((bs.clm_apply ts).clm_apply ts)).div (qS.pow 2)
      (fun z hz=>pow_ne_zero 2 (safe z hz).ne')
  have bkS : ContDiffOn ℝ ∞ (fun z=>B z (T z) K) O := (bs.clm_apply ts).clm_apply contDiffOn_const
  have bS : ContDiffOn ℝ ∞ b O :=
    ((bs.clm_apply contDiffOn_const).clm_apply contDiffOn_const).sub (coeffS.mul (bkS.mul bkS))
  have neg (z : SpaceTimeModel) (hz : z∈O) : b z<0 := by
    have ratio : 0≤(2+B z (T z) (T z))/(q z)^2 := by
      apply div_nonneg
      · linarith only [safe z hz]
      · exact sq_nonneg _
    exact (sub_le_self _ (mul_nonneg ratio (mul_self_nonneg _))).trans_lt (timelike z hz).1
  have A0 : ContDiffOn ℝ ∞ (fun z=>chartB A z K K) O := by
    have sc (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>A z i j*(K i*K j)) O :=
      (as i j).mul contDiffOn_const
    have sum : ContDiffOn ℝ ∞
        (fun z=>∑ i : Ix4,∑ j : Ix4,A z i j*(K i*K j)) O :=
      ContDiffOn.sum (fun i _=>ContDiffOn.sum (fun j _=>sc i j))
    simpa only [chartB_eval,mul_assoc,mul_comm,mul_left_comm] using sum
  have cS : ContDiffOn ℝ ∞ C O :=
    (A0.div (qS.mul bS) (fun z hz=>mul_ne_zero (safe z hz).ne' (neg z hz).ne)).pow 2
  have cP (z : SpaceTimeModel) (hz : z∈O) : 0<C z :=
    sq_pos_of_ne_zero (div_ne_zero (timelike z hz).2.ne (mul_ne_zero (safe z hz).ne' (neg z hz).ne))
  have cR (z : SpaceTimeModel) (hz : z∈O) : C (r z)=C z := by
    have tt : B (r z) (T (r z)) (T (r z))=B z (T z) (T z) := by
      rw [turnT z hz]
      exact turnB z hz _ _
    have qR : q (r z)=q z := congrArg (fun v : ℝ=>1+v) tt
    have bb := turnB z hz K K
    change B (r z) (r K) (r K)=_ at bb
    rw [turnK] at bb
    have bK : B (r z) K K=B z K K := by
      simpa only [map_neg,_root_.neg_apply,neg_neg] using bb
    have tB := turnB z hz (T z) K
    change B (r z) (r (T z)) (r K)=_ at tB
    rw [←turnT z hz,turnK,map_neg] at tB
    have tk : B (r z) (T (r z)) K= -(B z (T z) K) := by rw [←tB,neg_neg]
    have bR : b (r z)=b z := by
      dsimp only [b]
      rw [bK,tt,qR,tk]
      ring
    have aa := actualFace_ambient_reflection_metric_all_slots A turnA z K K
    rw [turnK] at aa
    have aR : chartB A (r z) K K=chartB A z K K := by
      simpa only [map_neg,_root_.neg_apply,neg_neg] using aa
    dsimp only [C]
    rw [aR,qR,bR]
  refine ⟨cS,cP,cR,fun i j=>cS.mul (as i j),?_,?_⟩
  · intro z hz
    ext i j
    have a : actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*A (r z) i j=A z i j := by
      have read : actualGraphFaceMetricPull A z i j=A z i j :=
        congrArg (fun P : Cov2=>P z i j) turnA
      change actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*
        A (actualFaceReflectLinear z) i j=A z i j
      rw [actualFaceReflectLinear_reads_same z]
      simpa only [actualGraphFaceMetricPull] using read
    change actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*
      (C (actualGraphSpacetimeFaceReflect z)*A (actualGraphSpacetimeFaceReflect z) i j)=C z*A z i j
    rw [←actualFaceReflectLinear_reads_same z,cR z hz,←a]
    ring
  · intro z v w
    rw [chartB_eval,chartB_eval]
    simp only [G,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

#print axioms the_same_signed_finite_regular_sharp_and_original_metric_reads_give_an_even_smooth_positive_Gauss_scale_and_preserve_the_actual_copied_tensor
end
end EMClassification.Tod3.C30RSeatFlux
