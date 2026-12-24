import TOD4_GRAPH_APPENDIX_ACTUAL_PRODUCE_SIGNED_GAP_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_CLIPPED_SCALED_QUOTIENT_R2

/-! The actual local quasilinear quotient oscillation step. Both
positive gaps consume the same bounded extension and the very same
inhomogeneous equation. Constants are picked before the center,
radius, sign, quotient or threshold. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_original_inhomogeneous_oscillation_step
    {c₀ M J₀ J₁ D₀ : ℝ} (hc : 0<c₀) (hM : 0≤M)
    (hJ₀ : 0≤J₀) (hJ₁ : 0≤J₁) (hD₀ : 0≤D₀) :
    ∃ η>0,η≤1 ∧
    ∀ (A : SpaceModel→Ix3→Ix3→ℝ) (P c : SpaceModel→Ix3→ℝ) (Q w : SpaceModel→ℝ)
      (C : NNReal) (z : SpaceModel) (l S r : ℝ),
    LipschitzWith C w → l≤S → 0<r → r≤1 →
    (∀ x∈closedBall z r,w x∈Icc l S) →
    (∀ i j,Measurable (fun y=>A y i j)) →
    (∀ i,Measurable (fun y=>P y i)) →
    (∀ i,Measurable (fun y=>c y i)) → Measurable Q →
    (∀ φ : SpaceModel→ℝ,∀ C' : NNReal,LipschitzWith C' φ →
      tsupport φ⊆closedBall z (r/2) → (∫ x,actualGraphInhomogeneousIntegrand A P c Q w φ x)=0) →
    let T := actualGraphDilate z r
    (∀ᵐ y ∂ActualGraphOscMeasure (1/4),∀ i j,|A (T y) i j|≤M) →
    (∀ᵐ y ∂ActualGraphOscMeasure (1/4),∀ i,|P (T y) i|≤J₀) →
    (∀ᵐ y ∂ActualGraphOscMeasure (1/4),∀ i,|c (T y) i|≤J₁) →
    (∀ᵐ y ∂ActualGraphOscMeasure (1/4),|Q (T y)|≤D₀) →
    (∀ᵐ y ∂ActualGraphOscMeasure (1/4),∀ a : SpaceModel,c₀*‖a‖^2≤
      ∑ i : Ix3,(∑ j : Ix3,A (T y) i j*a j)*a i) →
    ∃ L U : ℝ,l≤L ∧ U≤S ∧ L≤U ∧
      U-L≤(1-η/2)*(S-l)+r ∧ ∀ y∈ball z (r/16),w y∈Icc L U := by
  obtain ⟨η,hη,hη₁,ho⟩ := actualGraph_same_signed_gap_oscillation
    (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4≤1) hc hM hJ₀ hJ₁ hD₀
  refine ⟨η,hη,hη₁,?_⟩
  intro A P c Q w C z l S r hw hl hr hr₁ hW hMA hMP hMc hMQ hWeak
  dsimp only
  intro hA hP hC hQ hEll
  obtain ⟨W,K,hK,hB,hRead,hDW⟩ := actualGraph_one_actual_bounded_scaled_quotient w hw z r (1/2) 1 l S
    hr (by norm_num) hl (by simpa only [mul_one] using hW)
  let vP := fun y=>W y-l+r
  let vN := fun y=>S-W y+r
  let B := S-l+r
  have LP : LipschitzWith K vP := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hK.dist_le_mul x y
    simpa only [vP,Real.dist_eq,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right] using h
  have LN : LipschitzWith K vN := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (horizon_lipschitz_const_sub W S hK).dist_le_mul x y
    simpa only [vN,Real.dist_eq,add_sub_add_right_eq_sub] using h
  have BP (y : SpaceModel) : vP y∈Icc r B := by
    change r≤W y-l+r ∧ W y-l+r≤S-l+r
    exact ⟨by linarith only [(hB y).1],by linarith only [(hB y).2]⟩
  have BN (y : SpaceModel) : vN y∈Icc r B := by
    change r≤S-W y+r ∧ S-W y+r≤S-l+r
    exact ⟨by linarith only [(hB y).2],by linarith only [(hB y).1]⟩
  have E : 2*(1/4:ℝ)=1/2 := by norm_num
  have Dp : ∀ᵐ y ∂(volume : Measure SpaceModel),y∈closedBall (0:SpaceModel) (2*(1/4:ℝ)) →
      ∀ i : Ix3,fderiv ℝ vP y (horizonWrittenBasis i)=
        1*r*fderiv ℝ w (actualGraphDilate z r y) (horizonWrittenBasis i) := by
    rw [E]
    filter_upwards [hDW] with y hy h i
    have e : vP=(fun y=>W y+(r-l)) := by funext y; dsimp only [vP]; ring
    rw [e,fderiv_add_const,one_mul,hy h]
  have Dn : ∀ᵐ y ∂(volume : Measure SpaceModel),y∈closedBall (0:SpaceModel) (2*(1/4:ℝ)) →
      ∀ i : Ix3,fderiv ℝ vN y (horizonWrittenBasis i)=
        (-1)*r*fderiv ℝ w (actualGraphDilate z r y) (horizonWrittenBasis i) := by
    rw [E]
    filter_upwards [hDW] with y hy h i
    have e : vN=(fun y=>(S+r)-W y) := by funext y; dsimp only [vN]; ring
    rw [e,fderiv_const_sub]
    change -(fderiv ℝ W y (horizonWrittenBasis i))=_
    rw [hy h]
    ring
  have hw' (φ : SpaceModel→ℝ) (C' : NNReal) (hlip : LipschitzWith C' φ)
      (hsp : tsupport φ⊆closedBall z (r*(2*(1/4:ℝ)))) :
      (∫ x,actualGraphInhomogeneousIntegrand A P c Q w φ x)=0 :=
    hWeak φ C' hlip (by
      have EQ : r*(2*(1/4:ℝ))=r/2 := by ring
      rw [EQ] at hsp
      exact hsp)
  obtain ⟨plus⟩ := actualGraph_rescaled_gap_from_original_weak_source A P c Q w vP z r (1/4) 1
    c₀ M J₀ J₁ D₀ hr hr₁ (by norm_num) hJ₁ K B LP BP hMA hMP hMc hMQ Dp hw'
    hA hP hC hQ hEll
  obtain ⟨minus⟩ := actualGraph_rescaled_gap_from_original_weak_source A P c Q w vN z r (1/4) (-1)
    c₀ M J₀ J₁ D₀ hr hr₁ (by norm_num) hJ₁ K B LN BN hMA hMP hMc hMQ Dn hw'
    hA hP hC hQ hEll
  obtain ⟨L,U,hL,hU,hLU,hPrice,hInner⟩ := ho W l S r hl hr hB plus minus
  refine ⟨L,U,hL,hU,hLU,hPrice,?_⟩
  intro x hx
  let y := actualGraphUndilate z r x
  have hY : ‖y‖<(1:ℝ)/16 := by
    have d : ‖x-z‖<r/16 := by simpa only [mem_ball,dist_eq_norm] using hx
    change ‖r⁻¹ • (x-z)‖<_
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,mul_comm,←div_eq_mul_inv]
    apply (div_lt_iff₀ hr).2
    linarith only [d]
  have hI : y∈ball (0:SpaceModel) ((1/4)/4) := by
    rw [mem_ball,dist_zero_right]
    exact hY.trans_le (by norm_num)
  have hEq : W y=w x := by
    have hE : y∈closedBall (0:SpaceModel) 1 := by
      rw [mem_closedBall,dist_zero_right]
      exact hY.le.trans (by norm_num)
    rw [hRead hE]
    change w (actualGraphDilate z r (actualGraphUndilate z r x))=_
    rw [actualGraph_undilation_dilation z hr.ne']
  rw [←hEq]
  exact hInner y hI

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_original_inhomogeneous_oscillation_step
