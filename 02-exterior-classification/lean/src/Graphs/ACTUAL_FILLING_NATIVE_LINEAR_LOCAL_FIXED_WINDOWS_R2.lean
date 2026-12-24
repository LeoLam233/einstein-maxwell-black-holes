import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_FULL_LINEAR_HOLDER_PRICE_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_LOCAL_HEIGHT_OSCILLATION_R2
import TOD4_SCHAUDER_ACTUAL_COMPACT_SMOOTH_HOLDER_R3

/-! A single fixed physical coefficient window produces
both local height oscillation and all written Hölder jets.
The compact source and Hessian windows are chosen from the
actual smooth operator, before varying the forcing. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

structure ActualFillingFixedLinearWindow (z : SpaceModel) (R α : ℝ)
    (a : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : Ix3→SpaceModel→ℝ) where
  oscRadius : ℝ
  oscPos : 0<oscRadius
  jetRadius : ℝ
  jetPos : 0<jetRadius
  jet_le : jetRadius≤R/2
  price : ℝ
  priceNonneg : 0≤price
  estimate : ∀ (u f : SpaceModel→ℝ) (U S : ℝ),0≤U→0<S→
    ContDiffOn ℝ 2 u (ball z (2*R)) →
    (∀ x∈ball z R,|u x|≤U) →
    ActualGraphLocalScalarHolderBound (ball z R) α S f →
    (∀ x∈ball z R,actualNewtonMatrixContraction a (graphCoreHessian u) x=
      actualGraphDriftCorrectedLoad f b u x) →
    (∀ x∈closedBall z oscRadius,∀ y∈closedBall z oscRadius,|u x-u y|≤(U+S)/2) ∧
      ActualGraphLocalScalarHolderBound (closedBall z jetRadius) α (price*(U+S)) u ∧
      (∀ j,ActualGraphLocalScalarHolderBound (closedBall z jetRadius) α (price*(U+S))
        (graphDir (endUnitAxis j) u)) ∧
      ∀ i j,ActualGraphLocalScalarHolderBound (closedBall z jetRadius) α (price*(U+S))
        (fun y=>graphCoreHessian u y i j)

theorem actualFilling_fixed_linear_windows_from_true_smooth_coefficients
    (z : SpaceModel) (R α ℓ : ℝ) (R₀ : 0<R) (R₁ : R≤1/2)
    (α₀ : 0<α) (α₁ : α<1) (ℓ₀ : 0<ℓ)
    (a : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : Ix3→SpaceModel→ℝ)
    (aC : ∀ i j,ContDiffOn ℝ 1 (fun y=>a y i j) (ball z (2*R)))
    (bC : ∀ j,ContDiffOn ℝ 1 (b j) (ball z (2*R)))
    (sym : ∀ x∈ball z R,∀ i j,a x i j=a x j i)
    (ell : ∀ x∈ball z R,∀ v : SpaceModel,ℓ*‖v‖^2≤spinPhysicalQuadratic (a x) (fun i=>v i)) :
    Nonempty (ActualFillingFixedLinearWindow z R α a b) := by
  have dom : closedBall z R⊆ball z (2*R) := closedBall_subset_ball (by linarith only [R₀])
  have price (f : SpaceModel→ℝ) (C : ContDiffOn ℝ 1 f (ball z (2*R))) :
      ∃ c≥0,ActualGraphLocalScalarHolderBound (ball z R) α c f := by
    have d := actualGraph_Holder_coefficient_from_smooth_actual_range (ball z R) (closedBall z R)
      (isCompact_closedBall _ _) (convex_closedBall _ _) id f
      (fun x hx=>C.contDiffAt (isOpen_ball.mem_nhds (dom hx))) α 1 α₀ α₁.le zero_le_one
      (fun _ hx=>ball_subset_closedBall hx)
      (fun x hx y hy=>actualGraph_compact_ball_diameter_at_most_one z R R₁
        x (ball_subset_closedBall hx) y (ball_subset_closedBall hy))
      (fun _ _ _ _=>by simp)
    exact d
  choose c c₀ C using fun i j=>price (fun y=>a y i j) (aC i j)
  choose d d₀ D using fun j=>price (b j) (bC j)
  let B := ∑ i : Ix3,∑ j : Ix3,c i j
  let V := ∑ j : Ix3,d j
  have aH (i j : Ix3) : ActualGraphLocalScalarHolderBound (ball z R) α B (fun y=>a y i j) :=
    actualGraph_Holder_local_mono_constant _ _ _ B
      ((Finset.single_le_sum (f:=c i) (fun k _=>c₀ i k) (Finset.mem_univ j)).trans
       (Finset.single_le_sum (f:=fun k=>∑ l,c k l)
        (fun k _=>Finset.sum_nonneg (fun l _=>c₀ k l)) (Finset.mem_univ i))) _ (C i j)
  have bH (j : Ix3) : ActualGraphLocalScalarHolderBound (ball z R) α V (b j) :=
    actualGraph_Holder_local_mono_constant _ _ _ V
      (Finset.single_le_sum (fun k _=>d₀ k) (Finset.mem_univ j)) _ (D j)
  have B₀ : 0≤B := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>c₀ i j))
  have V₀ : 0≤V := Finset.sum_nonneg (fun j _=>d₀ j)
  have RR : R≤1 := R₁.trans (by norm_num)
  obtain ⟨s,s₀,_,OS⟩ := actualFilling_choose_fixed_local_height_oscillation_ball
    α ℓ B V α₀ α₁ ℓ₀ B₀ V₀ z R R₀ RR a b aH bH sym ell
  obtain ⟨r,r₀,M,M₀,JR⟩ := actualFilling_native_fixed_chart_full_linear_Holder_price
    z R α ℓ B V R₀ RR α₀ α₁ ℓ₀ B₀ V₀ a b aH bH sym ell
  let q := min (R/2) (r/2)
  have q₀ : 0<q := lt_min (half_pos R₀) (half_pos r₀)
  have incl : closedBall z q⊆ball z r :=
    closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self r₀))
  refine ⟨⟨s,s₀,q,q₀,min_le_left _ _,M,M₀,?_⟩⟩
  intro u f U S U₀ S₀ uc ub fh law
  obtain ⟨J₀,J₁,J₂⟩ := JR u f U S U₀ S₀.le (add_pos_of_nonneg_of_pos U₀ S₀) uc ub fh law
  exact ⟨OS u f U S U₀ S₀.le uc ub fh law,
    actualGraph_local_Holder_mono_domain _ _ incl _ _ _ J₀,
    fun j=>actualGraph_local_Holder_mono_domain _ _ incl _ _ _ (J₁ j),
    fun i j=>actualGraph_local_Holder_mono_domain _ _ incl _ _ _ (J₂ i j)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_fixed_linear_windows_from_true_smooth_coefficients