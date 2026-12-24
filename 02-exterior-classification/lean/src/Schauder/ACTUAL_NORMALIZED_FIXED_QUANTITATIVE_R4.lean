import TOD4_SCHAUDER_ACTUAL_SAME_NORMALIZED_CHART_R4
import TOD4_SCHAUDER_ACTUAL_HOLDER_SOURCE_UNIFORM_LINEAR_R3
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TOD4_HORIZONTAL_CONTACT_ACTUAL_COMPACT_LOCALIZATION_R2

/-! Solves the same normalized graph germ with two fixed
physical cutoffs. Neither auxiliary cutoff depends on the
small spatial scaling radius, nor on the weak Hessian. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

set_option maxHeartbeats 1400000 in
theorem actualGraph_normalized_fixed_cutoffs_quantitative
    (α : ℝ) (hα : 0<α) (hα₁ : α<1) :
    ∃ (D L : ℝ),0≤D ∧ 0≤L ∧ ∃ η χ : SpaceModel→ℝ,
    η=ᶠ[𝓝 (0:SpaceModel)] (fun _=>(1:ℝ)) ∧
    (∀ x∉closedBall (0:SpaceModel) 2,χ x=0) ∧
    (∃ K≥0,actualNewtonScalarHolderBound α K χ) ∧
    ∀ (u g : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (U G V B e : ℝ),0≤U → 0≤G → 0≤V → 0≤B → 0≤e →
    18*D*e≤1/2 → 9*e^2<1 →
    let O : Opens SpaceModel := ⟨ball (0:SpaceModel) 2,isOpen_ball⟩
    let μ := (volume : Measure SpaceModel).restrict O
    (∀ x∈O,∀ i j,A x i j=A x j i) →
    ActualGraphLocalScalarHolderBound O α U u →
    ActualGraphLocalScalarHolderBound O α G g →
    (∀ j,ActualGraphLocalScalarHolderBound O α V (v j)) →
    (∀ i j,ActualGraphLocalScalarHolderBound O α B (fun x=>A x i j)) →
    MemLp u 2 μ → (∀ j,MemLp (v j) 2 μ) → (∀ i j,MemLp (w i j) 2 μ) →
    (∀ j,TestedWeakDerivative volume O (endUnitAxis j) u (v j)) →
    (∀ i j,TestedWeakDerivative volume O (endUnitAxis i) (v j) (w i j)) →
    (∀ᵐ x ∂μ,actualNewtonMatrixContraction A (fun x i j=>w i j x) x=g x) →
    actualNewtonHolderMatrixBound α e (actualGraphCutSchauderB χ A) →
    ContDiff ℝ 2 (actualGraphWeakCutValue η u) ∧
    actualNewtonHolderMatrixBound α (2*D*L*(G+B*(U+V))) (graphCoreHessian (actualGraphWeakCutValue η u)) := by
  obtain ⟨D,hD,sol⟩ := actualGraph_same_normalized_local_Schauder α 2 hα hα₁ (by norm_num)
  obtain ⟨η,ηc,ηk,_,ηs,ηg⟩ := actualContact_one_local_cutoff (1/4) (1/2) 1
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨χ,χc,χk,_,χs,χg⟩ := actualContact_one_local_cutoff 1 (3/2) 2
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨K,hK,sK⟩ := actualGraph_smooth_compact_Holder_price χ (χc.of_le (by simp)) χk α hα hα₁.le
  have η₀ := ηg 0 (mem_closedBall_self (by norm_num : (0:ℝ)≤1/4))
  have cχ (x : SpaceModel) (hx : x∉closedBall (0:SpaceModel) 2) : χ x=0 :=
    image_eq_zero_of_notMem_tsupport (fun h=>hx (ball_subset_closedBall (χs h)))
  let O : Opens SpaceModel := ⟨ball (0:SpaceModel) 2,isOpen_ball⟩
  let μ := (volume : Measure SpaceModel).restrict O
  let _ : IsFiniteMeasure μ :=
    ⟨by rw [show μ=(volume : Measure SpaceModel).restrict (ball (0:SpaceModel) 2) from rfl,
        Measure.restrict_apply_univ]
        exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall (0:SpaceModel) 2).measure_lt_top⟩
  have ηt : SmoothLocalTest O η := ⟨ηc,ηk,ηs.trans (ball_subset_ball (by norm_num))⟩
  obtain ⟨S,S₀,low⟩ := actualGraph_cutoff_Holder_lower_source_uniform_linear O η ηt α hα hα₁.le
  refine ⟨D,S,hD,S₀,η,χ,η₀,cχ,⟨K,hK,sK⟩,?_⟩
  intro u g v w A U G V B e hU hG hV hB he h₂ h₃
  dsimp only
  intro sym uH gH vH AH iu iv iw du dv eq bp
  have plateau (x : SpaceModel) (hx : x∈tsupport η) : χ x=1 :=
    (χg x (ball_subset_closedBall (ηs hx))).self_of_nhds
  have bSupp (x : SpaceModel) (hx : x∉closedBall (0:SpaceModel) 2) (i j : Ix3) :
      actualGraphCutSchauderB χ A x i j=0 := by simp only [actualGraphCutSchauderB,cχ x hx,zero_mul]
  have hSupp : tsupport (actualGraphCutSchauderH η u g v A)⊆closedBall (0:SpaceModel) 2 :=
    (actualGraph_fixed_cutoff_support_of_true_lower_source η u g v A).trans
      (ηs.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))))
  let L := S*(G+B*(U+V))
  have hL : 0≤L := mul_nonneg S₀ (add_nonneg hG (mul_nonneg hB (add_nonneg hU hV)))
  have H := low u g v A G U V B hG hU hV hB gH uH vH AH
  obtain ⟨⟨Cη,Cη₀,Cηh⟩,dη,_⟩ := actualGraph_same_cutoff_three_differential_prices η ηc ηk α hα hα₁.le
  obtain ⟨Cw,Cw₀,Cwh⟩ := actualGraph_cut_local_scalarHolder_exists_price O α Cη U Cη₀ hU η u
    (fun x hx=>image_eq_zero_of_notMem_tsupport (fun h=>hx (ηt.2.2 h))) Cηh uH
  have vg (j : Ix3) : ∃ C≥0,actualNewtonScalarHolderBound α C (actualGraphWeakCutGradient η u v j) := by
    obtain ⟨Cs,hCs,S⟩ := dη j
    obtain ⟨C₀,c₀,T⟩ := actualGraph_cut_local_scalarHolder_exists_price O α Cη V Cη₀ hV η (v j)
      (fun x hx=>image_eq_zero_of_notMem_tsupport (fun h=>hx (ηt.2.2 h))) Cηh (vH j)
    obtain ⟨C₁,c₁,Q⟩ := actualGraph_cut_local_scalarHolder_exists_price O α Cs U hCs hU
      (graphDir (endUnitAxis j) η) u
      (fun x hx=>image_eq_zero_of_notMem_tsupport (fun h=>hx ((ηt.directional (endUnitAxis j)).2.2 h))) S uH
    refine ⟨C₀+C₁,add_nonneg c₀ c₁,?_⟩
    exact actualNewton_scalar_Holder_add _ _ α C₀ C₁ T Q
  choose Cv Cv₀ Cvh using vg
  let C₀ := Cw+∑ j : Ix3,Cv j
  have C₀n : 0≤C₀ := add_nonneg Cw₀ (Finset.sum_nonneg (fun j _=>Cv₀ j))
  have W (x y : SpaceModel) :
      |actualGraphWeakCutValue η u x-actualGraphWeakCutValue η u y|≤C₀*‖x-y‖^α :=
    (Cwh.2 x y).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Finset.sum_nonneg (fun j _=>Cv₀ j))) (Real.rpow_nonneg (norm_nonneg _) _))
  have VG (j : Ix3) (x y : SpaceModel) :
      |actualGraphWeakCutGradient η u v j x-actualGraphWeakCutGradient η u v j y|≤C₀*‖x-y‖^α := by
    have Cj : Cv j≤∑ l : Ix3,Cv l :=
      Finset.single_le_sum (fun l _=>Cv₀ l) (Finset.mem_univ j)
    exact ((Cvh j).2 x y).trans (mul_le_mul_of_nonneg_right
      (Cj.trans (le_add_of_nonneg_left Cw₀)) (Real.rpow_nonneg (norm_nonneg _) _))
  have h2 : 18*D*e<1 := h₂.trans_lt (by norm_num)
  have P := sol O η χ u g v w A ηt plateau sym iu iv iw du dv eq L e C₀ hL he C₀n
    h2 h₃ hSupp bSupp H bp W VG
  have den : 0<1-18*D*e := sub_pos.mpr h2
  have bound : (D*L)/(1-18*D*e)≤2*D*L := by
    apply (div_le_iff₀ den).mpr
    have h := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hD hL)
    nlinarith only [h]
  have bound' : (D*L)/(1-18*D*e)≤2*D*S*(G+B*(U+V)) :=
    bound.trans_eq (by unfold L; ring)
  refine ⟨P.1,fun x i j=>(P.2.1 x i j).trans bound',?_⟩
  intro x y i j
  exact (P.2.2 x y i j).trans (mul_le_mul_of_nonneg_right bound' (Real.rpow_nonneg (norm_nonneg (x-y)) _))
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_normalized_fixed_cutoffs_quantitative
