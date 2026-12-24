import TOD4_HORIZON_ACTUAL_AFFINE_FLUX_WEAK_CHAIN_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_NONDIVERGENCE_DENSITY
import TOD4_GRAPH_APPENDIX_ACTUAL_BOOTSTRAP_DIFF_WEAK
import TOD4_SCHAUDER_ACTUAL_HOLDER_MATRIX_CONTRACTION_R2

/-! True affine-slope horizon graph: the same signed weak
law implies A:D²b=−(∂A)Db−∂C on the original smaller ball.
No virtual source field or smooth representative is substituted. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_compact_coefficient_integrableOn
    (K : Set SpaceModel) (hK : IsCompact K) (a f : SpaceModel→ℝ)
    (c : ContinuousOn a K) (I : IntegrableOn f K volume) :
    IntegrableOn (fun x=>a x*f x) K volume := by
  classical
  let μ := (volume : Measure SpaceModel).restrict K
  let b := K.piecewise a 0
  have bm : Measurable b := c.measurable_piecewise continuous_const.continuousOn hK.measurableSet
  have E : b=ᵐ[μ] a := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact piecewise_eq_of_mem K a 0 hx
  have am := bm.aestronglyMeasurable.congr E
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn c
  refine (I.abs.const_mul M).mono' (am.mul I.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  change ‖a x*f x‖≤M*|f x|
  rw [norm_mul,Real.norm_eq_abs (f x)]
  exact mul_le_mul_of_nonneg_right (hM x hx) (abs_nonneg _)

def actualGraphAffineSlopeSource
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (C : Ix3→SpaceModel→ℝ)
    (V : Ix3→SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  -(∑ i : Ix3,((∑ j : Ix3,chartDirectional (endUnitAxis i) (fun x=>A x i j) x*V j x)+
    chartDirectional (endUnitAxis i) (C i) x))

set_option maxHeartbeats 1400000 in
theorem actualGraph_actual_affine_slope_nondivergence
    (z : SpaceModel) (r R : ℝ) (hr : r<R)
    (V : Ix3→SpaceModel→ℝ) (W : Ix3→Ix3→SpaceModel→ℝ)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (C : Ix3→SpaceModel→ℝ)
    (vI : ∀ j,IntegrableOn (V j) (closedBall z R) volume)
    (wI : ∀ i j,IntegrableOn (W i j) (closedBall z R) volume)
    (vC : ∀ j,ContinuousOn (V j) (ball z R))
    (aC : ∀ i j,ContDiffOn ℝ 1 (fun x=>A x i j) (ball z R))
    (cC : ∀ i,ContDiffOn ℝ 1 (C i) (ball z R))
    (H : ∀ i j,TestedWeakDerivative volume ⟨ball z R,isOpen_ball⟩ (endUnitAxis i) (V j) (W i j))
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest ⟨ball z R,isOpen_ball⟩ φ→
      (∫ x,stationaryGraphWeakIntegrand
        (fun y i=>(∑ j : Ix3,A y i j*V j y)+C i y) (fun _=>0) φ x)=0) :
    ∀ᵐ x ∂(volume : Measure SpaceModel).restrict (ball z r),
      actualNewtonMatrixContraction A (fun y i j=>W i j y) x=actualGraphAffineSlopeSource A C V x := by
  let U : Opens SpaceModel := ⟨ball z r,isOpen_ball⟩
  let Y := fun i x=>(∑ j : Ix3,A x i j*V j x)+C i x
  let X := fun i x=>(∑ j : Ix3,(chartDirectional (endUnitAxis i) (fun y=>A y i j) x*V j x+
    A x i j*W i j x))+chartDirectional (endUnitAxis i) (C i) x
  let K := closedBall z r
  have Kc : IsCompact K := isCompact_closedBall _ _
  have KB : K⊆ball z R := closedBall_subset_ball hr
  have cp (i : Ix3) : ContinuousOn (Y i) U :=
    ((continuousOn_finsetSum _ (fun j _=>((aC i j).continuousOn.mul (vC j)))).add (cC i).continuousOn).mono
      (ball_subset_ball hr.le)
  have t (i : Ix3) : TestedWeakDerivative volume U (endUnitAxis i) (Y i) (X i) :=
    actualGraph_original_affine_slope_flux_weak_chain z r R hr i V (W i) (fun j x=>A x i j)
      (C i) vI (wI i) (aC i) (cC i) (H i)
  have d₁ (i j : Ix3) : ContinuousOn (chartDirectional (endUnitAxis i) (fun y=>A y i j)) K :=
    (((ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i)).continuous.comp_continuousOn
      ((aC i j).continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num))).mono KB)
  have c₁ (i : Ix3) : ContinuousOn (chartDirectional (endUnitAxis i) (C i)) K :=
    (((ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i)).continuous.comp_continuousOn
      ((cC i).continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num))).mono KB)
  have X₁ (i : Ix3) : IntegrableOn (X i) U volume := by
    have J (j : Ix3) : IntegrableOn
        (fun x=>chartDirectional (endUnitAxis i) (fun y=>A y i j) x*V j x+A x i j*W i j x) K volume :=
      (actualGraph_compact_coefficient_integrableOn K Kc _ _ (d₁ i j)
        ((vI j).mono_set (KB.trans ball_subset_closedBall))).add
      (actualGraph_compact_coefficient_integrableOn K Kc _ _ ((aC i j).continuousOn.mono KB)
        ((wI i j).mono_set (KB.trans ball_subset_closedBall)))
    have I : IntegrableOn (X i) K volume :=
      (integrable_finsetSum _ (fun j _=>J j)).add ((c₁ i).integrableOn_compact Kc)
    exact I.mono_set ball_subset_closedBall
  have Z : IntegrableOn (fun _ : SpaceModel=>(0:ℝ)) U volume := integrable_zero _ _ _
  have Q (φ : SpaceModel→ℝ) (hφ : SmoothLocalTest U φ) :
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>Y i y) (fun _=>0) φ x)=0 :=
    weak φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans (ball_subset_ball hr.le)⟩
  have R₀ : ∀ᵐ x ∂(volume : Measure SpaceModel).restrict U,(∑ i : Ix3,X i x)=0 :=
    actualGraph_original_weak_flux_same_divergence_density U Y X (fun _=>0)
      cp continuousOn_const X₁ Z t Q
  apply R₀.mono
  intro x hx
  simp only [X,Finset.sum_add_distrib] at hx
  unfold actualNewtonMatrixContraction actualGraphAffineSlopeSource
  rw [Finset.sum_add_distrib]
  linarith only [hx]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_compact_coefficient_integrableOn
#print axioms EMClassification.Tod4.actualGraph_actual_affine_slope_nondivergence
