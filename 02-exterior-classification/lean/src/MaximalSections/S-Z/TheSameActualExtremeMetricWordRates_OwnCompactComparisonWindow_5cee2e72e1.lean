import C30RTod5TheTrueFirstAndSecondWrittenAxisWordsOfTheOriginalExtremeMetricProvideTheirFullOperatorNormsOnTheSameNativeRoomR2
import TOD2_CORNER_GNC_ACTUAL_ALL_FLAT_WORDS_COMPACT_RADIAL_PRICE_R3

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap WedgeEdge
open Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel

/-- A genuine native all-time coordinate-word price on a fixed
compact comparison window yields the unscaled operator reserve
of the same written family through order two. No differentiability
of that family at epsilon zero is assumed. -/
theorem c30rTod5_uniform_original_native_words_on_the_same_compact_comparison_window_pay_its_entire_two_jet_operator_reserve
    (Q:ℝ→E→ℝ)(f:E→ℝ)(O K:Set E)(Oo:IsOpen O)(Kc:IsCompact K)(KO:K⊆O)
    (η:ℝ)(value:ContDiffOn ℝ ∞ f O)(native:∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (Q ε) O)
    (rate:∀I:List Ix4,∃C≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,
      |gncActualOrdinaryWord I (Q ε) z-gncActualOrdinaryWord I f z|≤C*ε):
    let A:=∑i:Ix4,‖axisRead i‖
    ∃B≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,
      |Q ε z|≤B ∧ ‖fderiv ℝ (Q ε) z‖≤A*B ∧
      ‖fderiv ℝ (fderiv ℝ (Q ε)) z‖≤A*(A*B):=by
  intro A
  have fc(I:List Ix4):ContDiffOn ℝ ∞ (gncActualOrdinaryWord I f) O:=by
    induction I with
    | nil => exact value
    | cons i I h =>
      exact gnc_actual_smooth_partial_on_open _ O Oo h i
  have cost(I:List Ix4):∃B≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,|gncActualOrdinaryWord I (Q ε) z|≤B:=by
    obtain ⟨c,c0,hr⟩:=rate I
    obtain ⟨d,hd⟩:=Kc.bddAbove_image ((fc I).continuousOn.abs.mono KO)
    let B:=c*max 0 η+max 0 d
    have B0:0≤B:=add_nonneg (mul_nonneg c0 (le_max_left _ _)) (le_max_left _ _)
    refine ⟨B,B0,?_⟩
    intro ε he z hz
    let w:=gncActualOrdinaryWord I (Q ε) z
    let v:=gncActualOrdinaryWord I f z
    have q:|v|≤d:=hd (mem_image_of_mem _ hz)
    have r:|w-v|≤c*ε:=hr ε he z hz
    calc
      |w|=|(w-v)+v|:=by rw [sub_add_cancel]
      _≤|w-v|+|v|:=abs_add_le _ _
      _≤B:=add_le_add (r.trans (mul_le_mul_of_nonneg_left (he.2.le.trans (le_max_right _ _)) c0)) (q.trans (le_max_right _ _))
  obtain ⟨b,b0,Hb⟩:=cost []
  choose c c0 Hc using fun i:Ix4=>cost [i]
  choose e e0 He using fun i j:Ix4=>cost [i,j]
  let C:=∑i:Ix4,c i
  let D:=∑i:Ix4,∑j:Ix4,e i j
  let B:=b+C+D
  have C0:0≤C:=Finset.sum_nonneg (fun i _=>c0 i)
  have d₀(i:Ix4):0≤∑j:Ix4,e i j:=Finset.sum_nonneg (fun j _=>e0 i j)
  have D0:0≤D:=Finset.sum_nonneg (fun i _=>d₀ i)
  have bB:b≤B:=(le_add_of_nonneg_right C0).trans (le_add_of_nonneg_right D0)
  have cB(i:Ix4):c i≤B:=
    (Finset.single_le_sum (fun j _=>c0 j) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left b0).trans (le_add_of_nonneg_right D0))
  have eB(i j:Ix4):e i j≤B:=
    (Finset.single_le_sum (fun k _=>e0 i k) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (fun k _=>d₀ k) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (add_nonneg b0 C0)))
  refine ⟨B,add_nonneg (add_nonneg b0 C0) D0,?_⟩
  intro ε hε z hz
  have smooth:ContDiffAt ℝ ∞ (Q ε) z:=(native ε hε).contDiffAt (Oo.mem_nhds (KO hz))
  have p(i:Ix4):|chartPartial (Q ε) z i|≤B:=(Hc i ε hε z hz).trans (cB i)
  have q(i j:Ix4):|chartPartial (fun y=>chartPartial (Q ε) y j) z i|≤B:=
    (He i j ε hε z hz).trans (eB i j)
  exact ⟨(Hb ε hε z hz).trans bB,
    c30rTod5_the_same_true_four_axis_words_pay_the_entire_first_and_second_operator_derivative_norms
      (Q ε) z smooth B (add_nonneg (add_nonneg b0 C0) D0) p q⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_uniform_original_native_words_on_the_same_compact_comparison_window_pay_its_entire_two_jet_operator_reserve
