import TOD2_NORM_ACTUAL_HODGE_PHASE_COEFFICIENTS_R5
import TOD2_NORM_ACTUAL_LINEAR_COEFFICIENT_FIRST_PRICE
import TOD2_NORM_ACTUAL_SIMULTANEOUS_PHASE_COEFFICIENTS
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniform native twist word prices on one nondegenerate
phase neighborhood of a (possibly null-time) Lorentz matrix.
No positive time lapse is used in choosing this neighborhood. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 3900000

abbrev NormNativePhaseEntries := Ix4→Ix4→ℝ
private abbrev NormHodgeRowWords := (Ix4×Ix4)×(Ix4×Ix4)

def normNativePhaseMatrix (G:NormNativePhaseEntries) : FourMatrix := fun i j=>G i j

theorem norm_actual_negative_phase_closed_ball (G₀:NormNativePhaseEntries)
    (neg:(normNativePhaseMatrix G₀).det<0) :
    ∃d>0,∀G∈Metric.closedBall G₀ d,(normNativePhaseMatrix G).det<0 := by
  have g (i j:Ix4) : ContDiff ℝ ∞ (fun G:NormNativePhaseEntries=>G i j) :=
    by
      let L₁ : NormNativePhaseEntries→L[ℝ](Ix4→ℝ) := ContinuousLinearMap.proj i
      let L₂ : (Ix4→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj j
      exact (L₂.comp L₁).contDiff
  have ds : ContDiffOn ℝ ∞ (fun G:NormNativePhaseEntries=>(normNativePhaseMatrix G).det) univ :=
    actualMatrix_det_contDiffOn univ normNativePhaseMatrix (fun i j=>(g i j).contDiffOn)
  have D : Continuous (fun G:NormNativePhaseEntries=>(normNativePhaseMatrix G).det) :=
    continuousOn_univ.mp ds.continuousOn
  have ns : {G:NormNativePhaseEntries | (normNativePhaseMatrix G).det<0}∈𝓝 G₀ :=
    D.continuousAt.preimage_mem_nhds (Iio_mem_nhds neg)
  obtain ⟨d,d0,dc⟩ := Metric.mem_nhds_iff.mp ns
  refine ⟨d/2,by positivity,?_⟩
  intro G hG
  exact dc (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hG).trans_lt (by linarith only [d0])))

theorem norm_actual_Hodge_field_native_word_prices
    (G₀:NormNativePhaseEntries) (neg:(normNativePhaseMatrix G₀).det<0) :
    ∃d>0,∃C>0,∀{E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g:E→NormNativePhaseEntries) (F:E→FourMatrix) (x u:E)
      (_r:DifferentiableAt ℝ g x) (_n:g x∈Metric.closedBall G₀ d)
      (_fr:∀a b,DifferentiableAt ℝ (fun y=>F y a b) x)
      (Y Y₁:ℝ) (_fb:∀a b,|F x a b|≤Y)
      (_fd:∀a b,|fderiv ℝ (fun y=>F y a b) x u|≤Y₁) (i j:Ix4),
      let W := fun y=>physicalPointDual (normNativePhaseMatrix (g y)) (F y) 1 i j
      DifferentiableAt ℝ W x ∧ |W x|≤16*C*Y ∧
        |fderiv ℝ W x u|≤16*C*(‖fderiv ℝ g x u‖*Y+Y₁) := by
  obtain ⟨d,d0,nd⟩ := norm_actual_negative_phase_closed_ball G₀ neg
  let K := Metric.closedBall G₀ d
  let S := {G:NormNativePhaseEntries | (normNativePhaseMatrix G).det<0}
  let A := fun m:NormHodgeRowWords=>fun G:NormNativePhaseEntries=>
    normActualHodgeCoefficient (normNativePhaseMatrix G) m.1.1 m.1.2 m.2.1 m.2.2
  have g (i j:Ix4) : ContDiff ℝ ∞ (fun G:NormNativePhaseEntries=>G i j) :=
    by
      let L₁ : NormNativePhaseEntries→L[ℝ](Ix4→ℝ) := ContinuousLinearMap.proj i
      let L₂ : (Ix4→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj j
      exact (L₂.comp L₁).contDiff
  have cG : Continuous (fun G:NormNativePhaseEntries=>(normNativePhaseMatrix G).det) := by
    apply continuousOn_univ.mp
    exact (actualMatrix_det_contDiffOn univ normNativePhaseMatrix (fun i j=>(g i j).contDiffOn)).continuousOn
  have O : IsOpen S := isOpen_lt cG continuous_const
  have reg (m:NormHodgeRowWords) (p:NormNativePhaseEntries) (h:p∈K) : ContDiffAt ℝ ∞ (A m) p := by
    have a := norm_actual_hodge_coefficient_smooth_on_negative_determinant S normNativePhaseMatrix
      (fun i j=>(g i j).contDiffOn) (fun _ hp=>hp) m.1.1 m.1.2 m.2.1 m.2.2
    exact (a p (nd p h)).contDiffAt (O.mem_nhds (nd p h))
  obtain ⟨C,c0,H,J⟩ := norm_actual_smooth_phase_family_uniform_bounds K G₀
    (Metric.mem_closedBall_self d0.le) (isCompact_closedBall _ _) (convex_closedBall _ _) A
    (fun m p h=>(reg m p h).of_le (by simp))
  refine ⟨d,d0,C,c0,?_⟩
  intro E _ _ v F x u r n fr Y Y₁ fb fd i j W
  let a := fun m:Ix4×Ix4=>A ((i,j),m) ∘ v
  let z := fun m:Ix4×Ix4=>fun y:E=>F y m.1 m.2
  have aR (m:Ix4×Ix4) : DifferentiableAt ℝ (a m) x :=
    ((reg ((i,j),m) (v x) n).differentiableAt (by simp)).comp x r
  have zero : 0≤C*‖fderiv ℝ v x u‖ := mul_nonneg c0.le (norm_nonneg _)
  have Q := norm_actual_finite_linear_expression_first_price a z x u C (C*‖fderiv ℝ v x u‖)
    Y Y₁ c0.le zero aR (fun m=>fr m.1 m.2) (fun m=>(H ((i,j),m) (v x) n).2)
    (fun m=>J v x u r n ((i,j),m)) (fun m=>fb m.1 m.2) (fun m=>fd m.1 m.2)
  have eq : W=(fun y:E=>∑m:Ix4×Ix4,a m y*z m y) := by
    funext y
    unfold W
    rw [norm_actual_hodge_same_input_two_form_linear_coefficients,Fintype.sum_prod_type]
    rfl
  rw [eq]
  have ncard : Fintype.card (Ix4×Ix4)=16 := by decide
  simp only [ncard,Nat.cast_ofNat] at Q
  exact ⟨Q.1,Q.2.1.trans_eq (by ring),Q.2.2.trans_eq (by ring)⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_negative_phase_closed_ball
#print axioms EMClassification.norm_actual_Hodge_field_native_word_prices
