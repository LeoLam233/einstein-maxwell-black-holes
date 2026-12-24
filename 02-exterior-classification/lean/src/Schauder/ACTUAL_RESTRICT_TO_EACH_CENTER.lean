import TOD4_SCHAUDER_ACTUAL_ORIGINAL_SOLUTION_C2_R3

/-! Recenter the same graph equation at every point of one
smaller open ball. No new graph or weak representative is
chosen for any of its centers. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

set_option maxHeartbeats 1300000 in
theorem actualGraph_original_weak_solution_is_C2_on_smaller_ball
    (z : SpaceModel) (R α c : ℝ) (hR : 0<R) (hα : 0<α) (hα₁ : α<1) (hc : 0≤c)
    (u src : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ)
    (sym : ∀ x∈ball z R,∀ i j,A x i j=A x j i)
    (pos : ∀ x∈ball z R,∀ q : Tangent,q≠0→0<spinPhysicalQuadratic (A x) q)
    (uH : ActualGraphLocalScalarHolderBound (closedBall z R) α c u)
    (gH : ActualGraphLocalScalarHolderBound (closedBall z R) α c src)
    (vH : ∀ j,ActualGraphLocalScalarHolderBound (closedBall z R) α c (v j))
    (AH : ∀ i j,ActualGraphLocalScalarHolderBound (closedBall z R) α c (fun x=>A x i j))
    (iu : MemLp u 2 ((volume : Measure SpaceModel).restrict (ball z R)))
    (iv : ∀ j,MemLp (v j) 2 ((volume : Measure SpaceModel).restrict (ball z R)))
    (iw : ∀ i j,MemLp (w i j) 2 ((volume : Measure SpaceModel).restrict (ball z R)))
    (du : ∀ j,TestedWeakDerivative volume (actualGraphAffineBall z R) (endUnitAxis j) u (v j))
    (dv : ∀ i j,TestedWeakDerivative volume (actualGraphAffineBall z R) (endUnitAxis i) (v j) (w i j))
    (eq : ∀ᵐ x ∂(volume : Measure SpaceModel).restrict (ball z R),
      actualNewtonMatrixContraction A (fun x i j=>w i j x) x=src x) :
    ContDiffOn ℝ 2 u (ball z (R/2)) := by
  intro x hx
  let U := actualGraphAffineBall x (R/2)
  let O := actualGraphAffineBall z R
  have s : closedBall x (R/2)⊆ball z R := by
    intro y hy
    have p : dist y x≤R/2 := hy
    have q : dist x z<R/2 := hx
    exact (dist_triangle y x z).trans_lt (by linarith only [p,q])
  have m : (U : Set SpaceModel)⊆O := ball_subset_closedBall.trans s
  have h : closedBall x (R/2)⊆closedBall z R := s.trans ball_subset_closedBall
  have hs (f : SpaceModel→ℝ) (C : ActualGraphLocalScalarHolderBound (closedBall z R) α c f) :
      ActualGraphLocalScalarHolderBound (closedBall x (R/2)) α c f :=
    ⟨fun y hy=>C.1 y (h hy),fun y hy t ht=>C.2 y (h hy) t (h ht)⟩
  have L := Measure.restrict_mono m (le_refl (volume : Measure SpaceModel))
  refine (actualGraph_original_weak_solution_is_C2_at x (R/2) α c (half_pos hR) hα hα₁ hc
    u src v w A (fun y hy=>sym y (m hy)) (pos x (ball_subset_ball (half_le_self hR.le) hx))
    (hs u uH) (hs src gH) (fun j=>hs _ (vH j)) (fun i j=>hs _ (AH i j))
    (iu.mono_measure L) (fun j=>(iv j).mono_measure L) (fun i j=>(iw i j).mono_measure L)
    (fun j φ hφ=>du j φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans m⟩)
    (fun i j φ hφ=>dv i j φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans m⟩)
    ((ae_restrict_iff' U.isOpen.measurableSet).mpr
      (((ae_restrict_iff' O.isOpen.measurableSet).mp eq).mono (fun _ H hx=>H (m hx))))).contDiffWithinAt

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_original_weak_solution_is_C2_on_smaller_ball