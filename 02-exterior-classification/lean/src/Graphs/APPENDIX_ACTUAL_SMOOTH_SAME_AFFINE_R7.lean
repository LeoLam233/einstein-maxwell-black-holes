import TOD4_GRAPH_APPENDIX_ACTUAL_AFFINE_WORD_C2_AT_R7
import TOD4_GRAPH_APPENDIX_ACTUAL_AXIS_SMOOTH_RECOMPOSE_R2

/-! Smoothness of the same original physical affine graph.
At each finite order the local radius is chosen anew at
each point of the original *fixed* open domain; no
countable intersection of shrunk sets is used. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

set_option maxHeartbeats 1650000 in
theorem actualGraph_true_original_affine_smooth
    (Ω : Opens SpaceModel) (O : Set (SpaceModel×ℝ)) (o : IsOpen O)
    (A : Ix3→Ix3→SpaceModel×ℝ→ℝ) (C : Ix3→SpaceModel×ℝ→ℝ)
    (u : SpaceModel→ℝ) (U₁ : ContDiffOn ℝ 1 u Ω)
    (J : MapsTo (fun x=>(x,u x)) Ω O)
    (a : ∀ i j,ContDiffOn ℝ ∞ (A i j) O) (c : ∀ i,ContDiffOn ℝ ∞ (C i) O)
    (sym : ∀ x∈Ω,∀ i j,A i j (x,u x)=A j i (x,u x))
    (ell : ℝ) (he : 0<ell)
    (E : ∀ x∈Ω,∀ v : SpaceModel,ell*‖v‖^2≤∑ i : Ix3,(∑ j : Ix3,A i j (x,u x)*v j)*v i)
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow
        (fun x i j=>A i j (x,u x)) (fun i x=>C i (x,u x)) u i y) (fun _=>0) φ x)=0) :
    ContDiffOn ℝ ∞ u Ω := by
  have T (n : ℕ) : ContDiffOn ℝ ((n:WithTop ENat)+1) u Ω := by
    induction n with
    | zero => exact U₁
    | succ n ih =>
      have e : (Nat.succ n:WithTop ENat)+1=(n:WithTop ENat)+2 := by
        rw [Nat.cast_succ,add_assoc]
        norm_num
      rw [e]
      apply actualGraph_all_top_axis_words_return_two_orders Ω n u ih
      intro I hI z hz
      let j := fun x=>(x,u x)
      have jc : ContinuousAt j z := continuousAt_id.prodMk
        (U₁.continuousOn.continuousAt (Ω.isOpen.mem_nhds hz))
      obtain ⟨ρ,hρ,Kρ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (J hz))
      let K := closedBall (j z) ρ
      have K₁ : K∈𝓝 (j z) := closedBall_mem_nhds _ hρ
      obtain ⟨r,hr,rK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
        (inter_mem (Ω.isOpen.mem_nhds hz) (jc.eventually K₁))
      let d := r/3
      have d₀ : 0<d := by dsimp [d]; positivity
      have D : ball z (2*d)⊆Ω := fun x hx=>(rK (closedBall_subset_closedBall
        (by dsimp [d]; linarith only [hr]) (ball_subset_closedBall hx))).1
      have Q : closedBall z d⊆Ω := fun _ hx=>(rK (closedBall_subset_closedBall
        (by dsimp [d]; linarith only [hr]) hx)).1
      have JK : MapsTo j (closedBall z d) K := fun _ hx=>(rK (closedBall_subset_closedBall
        (by dsimp [d]; linarith only [hr]) hx)).2
      have uC : ContDiffOn ℝ ((I.length:WithTop ENat)+1) u (ball z (2*d)) := by
        rw [hI]
        exact ih.mono D
      have W (φ : SpaceModel→ℝ) (hφ : SmoothLocalTest ⟨ball z (2*d),isOpen_ball⟩ φ) :
          (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow
            (fun x i j=>A i j (x,u x)) (fun i x=>C i (x,u x)) u i y) (fun _=>0) φ x)=0 :=
        weak φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans D⟩
      exact (actualGraph_true_affine_word_C2_at_center z d ell d₀ he A C O K o
        (isCompact_closedBall _ _) (convex_closedBall _ _) Kρ a c u I uC
        (fun _ hx=>J (D hx)) JK (fun x hx=>sym x (Q hx)) (fun x hx=>E x (Q hx)) W).contDiffWithinAt
  rw [contDiffOn_infty]
  intro n
  exact (T n).of_le (self_le_add_right _ _)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_original_affine_smooth