import TOD4_HORIZONTAL_AMBIENT_KOSZUL_R2
import TOD4_GLOBAL_ACTUAL_MAGNETIC_R9

/-! The Maxwell equation in three genuine moving horizontal
lifts, not three commuting constant axes. The stationary vertical
brackets supply the nonzero contact-source terms. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology BigOperators ContDiff
noncomputable section

abbrev HorE := SpaceTimeModel

def actualWrittenCyclicTwoJet (B : Cov2) (x U V W : HorE) : ℝ :=
  fderiv ℝ (chartB B) x U V W + fderiv ℝ (chartB B) x V W U +
    fderiv ℝ (chartB B) x W U V

theorem actualWritten_twoJet_axis
    (B : Cov2) (x : HorE) (hB : DifferentiableAt ℝ (chartB B) x) (i j k : Ix4) :
    fderiv ℝ (chartB B) x (eAxis i) (eAxis j) (eAxis k) =
      chartPartial (fun y => B y j k) x i := by
  have hJ : HasFDerivAt (fun _ : HorE => eAxis j) (0 : HorE →L[ℝ] HorE) x :=
    hasFDerivAt_const (𝕜:=ℝ) (eAxis j) x
  have hK : HasFDerivAt (fun _ : HorE => eAxis k) (0 : HorE →L[ℝ] HorE) x :=
    hasFDerivAt_const (𝕜:=ℝ) (eAxis k) x
  have he := ((hB.hasFDerivAt.clm_apply hJ).clm_apply hK).fderiv
  have h := congrArg (fun A : HorE →L[ℝ] ℝ => A (eAxis i)) he
  have hEq : (fun y => chartB B y (eAxis j) (eAxis k)) = fun y => B y j k :=
    funext fun y => chartB_axes B y j k
  unfold chartPartial
  simpa [hEq] using h.symm

theorem actualWritten_twoJet_expand
    (B : Cov2) (x U V W : HorE) (hB : DifferentiableAt ℝ (chartB B) x) :
    fderiv ℝ (chartB B) x U V W =
      ∑ i : Ix4,∑ j : Ix4,∑ k : Ix4,
        U i*V j*W k*chartPartial (fun y => B y j k) x i := by
  calc
    _ = ∑ k : Ix4,∑ j : Ix4,∑ i : Ix4,
        U i*V j*W k*chartPartial (fun y => B y j k) x i := by
      conv_lhs =>
        rw [←sum_smul_eAxis U,←sum_smul_eAxis V,←sum_smul_eAxis W]
      simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun i _ => ?_)))
      rw [actualWritten_twoJet_axis B x hB]
      ring
    _ = ∑ j : Ix4,∑ k : Ix4,∑ i : Ix4,
        U i*V j*W k*chartPartial (fun y => B y j k) x i := Finset.sum_comm
    _ = ∑ j : Ix4,∑ i : Ix4,∑ k : Ix4,
        U i*V j*W k*chartPartial (fun y => B y j k) x i :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

theorem horizontal_threeSum_rotation (f : Ix4 → Ix4 → Ix4 → ℝ) :
    (∑ j : Ix4,∑ k : Ix4,∑ i : Ix4,f i j k) = ∑ i : Ix4,∑ j : Ix4,∑ k : Ix4,f i j k := by
  calc
    _ = ∑ j : Ix4,∑ i : Ix4,∑ k : Ix4,f i j k :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

theorem actualWritten_closedTwo_all_tangents
    (B : Cov2) (x U V W : HorE) (hB : DifferentiableAt ℝ (chartB B) x)
    (hClosed : ∀ i j k, exteriorDerivative B x i j k = 0) :
    actualWrittenCyclicTwoJet B x U V W = 0 := by
  unfold actualWrittenCyclicTwoJet
  rw [actualWritten_twoJet_expand B x U V W hB,actualWritten_twoJet_expand B x V W U hB,
    actualWritten_twoJet_expand B x W U V hB]
  rw [horizontal_threeSum_rotation (fun i j k =>
    V j*W k*U i*chartPartial (fun y => B y k i) x j)]
  have hW :
      (∑ k : Ix4,∑ i : Ix4,∑ j : Ix4, W k*U i*V j*chartPartial (fun y => B y i j) x k) =
        ∑ i : Ix4,∑ j : Ix4,∑ k : Ix4, W k*U i*V j*chartPartial (fun y => B y i j) x k := by
    calc
      _ = ∑ i : Ix4,∑ k : Ix4,∑ j : Ix4, W k*U i*V j*chartPartial (fun y => B y i j) x k :=
        Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hW]
  simp_rw [←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  have h := hClosed i j k
  unfold exteriorDerivative at h
  linear_combination (U i*V j*W k)*h

theorem actualMovingTwo_pair_derivative
    (B : Cov2) (x A : HorE) (V W : HorE → HorE)
    (hB : DifferentiableAt ℝ (chartB B) x)
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    fderiv ℝ (fun y => chartB B y (V y) (W y)) x A =
      fderiv ℝ (chartB B) x A (V x) (W x) +
        chartB B x (fderiv ℝ V x A) (W x) + chartB B x (V x) (fderiv ℝ W x A) := by
  have h := congrArg (fun D : HorE →L[ℝ] ℝ => D A)
    ((hB.hasFDerivAt.clm_apply hV.hasFDerivAt).clm_apply hW.hasFDerivAt).fderiv
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply] at h
  exact h.trans (by ring)

theorem actualMovingTwo_closed_cyclic
    (B : Cov2) (x : HorE) (U V W : HorE → HorE)
    (hB : DifferentiableAt ℝ (chartB B) x)
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)
    (hClosed : ∀ i j k, exteriorDerivative B x i j k = 0)
    (hSkew : ∀ u v,chartB B x u v= -chartB B x v u) :
    chartFieldPairDeriv B U V W x+chartFieldPairDeriv B V W U x+chartFieldPairDeriv B W U V x =
      chartB B x (chartTrueFieldBracket U V x) (W x)+
      chartB B x (chartTrueFieldBracket V W x) (U x)+
      chartB B x (chartTrueFieldBracket W U x) (V x) := by
  have h := actualWritten_closedTwo_all_tangents B x (U x) (V x) (W x) hB hClosed
  unfold actualWrittenCyclicTwoJet at h
  unfold chartFieldPairDeriv chartTrueFieldBracket
  rw [actualMovingTwo_pair_derivative B x _ V W hB hV hW,
    actualMovingTwo_pair_derivative B x _ W U hB hW hU,
    actualMovingTwo_pair_derivative B x _ U V hB hU hV]
  simp only [map_sub,sub_apply]
  rw [hSkew (V x) (fderiv ℝ W x (U x)),hSkew (W x) (fderiv ℝ U x (V x)),
    hSkew (U x) (fderiv ℝ V x (W x))]
  linarith only [h]

theorem actualMovingTwo_horizontal_source
    (B : Cov2) (x Y : HorE) (U V W : HorE → HorE)
    (hB : DifferentiableAt ℝ (chartB B) x)
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)
    (hClosed : ∀ i j k, exteriorDerivative B x i j k = 0)
    (hSkew : ∀ u v,chartB B x u v= -chartB B x v u)
    (c0 c1 c2 : ℝ)
    (hUV : chartTrueFieldBracket U V x=c2 • Y)
    (hVW : chartTrueFieldBracket V W x=c0 • Y)
    (hWU : chartTrueFieldBracket W U x=c1 • Y) :
    chartFieldPairDeriv B U V W x+chartFieldPairDeriv B V W U x+chartFieldPairDeriv B W U V x =
      c0*chartB B x Y (U x)+c1*chartB B x Y (V x)+c2*chartB B x Y (W x) := by
  rw [actualMovingTwo_closed_cyclic B x U V W hB hU hV hW hClosed hSkew,hUV,hVW,hWU]
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualWritten_twoJet_axis
#print axioms EMClassification.Tod4.actualWritten_twoJet_expand
#print axioms EMClassification.Tod4.actualWritten_closedTwo_all_tangents
#print axioms EMClassification.Tod4.actualMovingTwo_pair_derivative
#print axioms EMClassification.Tod4.actualMovingTwo_closed_cyclic
#print axioms EMClassification.Tod4.actualMovingTwo_horizontal_source