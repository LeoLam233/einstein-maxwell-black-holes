import TOD4_GRAPH_APPENDIX_ACTUAL_AXIS_WORD_FINITE_R5

/-! All order-(n+1) jets of the original u gain a common
Hölder bound by applying the actual first-order estimates
to the finitely many order-n derivative rows. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

set_option maxHeartbeats 1350000 in
theorem actualGraph_true_affine_common_top_Holder
    (z : SpaceModel) (d ell : ℝ) (hd : 0<d) (he : 0<ell)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (C : Ix3→SpaceModel→ℝ)
    (u : SpaceModel→ℝ) (n : ℕ)
    (a : ∀ i j,ContDiffOn ℝ ((n:WithTop ENat)+1) (fun y=>A y i j) (ball z (2*d)))
    (c : ∀ i,ContDiffOn ℝ ((n:WithTop ENat)+1) (C i) (ball z (2*d)))
    (uC : ContDiffOn ℝ ((n:WithTop ENat)+1) u (ball z (2*d)))
    (E : ∀ x∈closedBall z d,∀ v : SpaceModel,ell*‖v‖^2≤
      ∑ i : Ix3,(∑ j : Ix3,A x i j*v j)*v i)
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest ⟨ball z (2*d),isOpen_ball⟩ φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow A C u i y)
        (fun _=>0) φ x)=0) :
    ∃ R>0,R≤d ∧ R≤1/2 ∧ ∃ α B : ℝ,0<α ∧ α<1 ∧ 0≤B ∧
      ∀ I : List Ix3,I.length≤n+1→ActualGraphLocalScalarHolderBound (closedBall z R) α B
        (actualGraphIteratedAxisDerivative I u) := by
  let Ω : Opens SpaceModel := ⟨ball z (2*d),isOpen_ball⟩
  apply actualGraph_actual_word_common_local_Holder z d hd (n+1) u
  intro I hI
  by_cases h : I.length≤n
  · have h' : (I.length:WithTop ENat)≤(n:WithTop ENat) := by exact_mod_cast h
    exact actualGraph_local_C1_gives_one_Holder z (2*d) (by positivity) _
      (actualGraph_original_axis_word_regular Ω I u 1 (uC.of_le (add_le_add_left h' 1)))
  · cases I with
    | nil => exact (h (Nat.zero_le n)).elim
    | cons k I =>
      have e : I.length=n := by
        simp only [List.length_cons] at h hI
        omega
      let v := actualGraphIteratedAxisDerivative I u
      let C' := actualGraphIteratedAffineLower A C u I
      have a' (i j : Ix3) : ContDiffOn ℝ ((I.length:WithTop ENat)+1) (fun y=>A y i j) Ω := by
        change ContDiffOn ℝ ((I.length:WithTop ENat)+1) (fun y=>A y i j) (ball z (2*d))
        rw [e]
        exact a i j
      have c' (i : Ix3) : ContDiffOn ℝ ((I.length:WithTop ENat)+1) (C i) Ω := by
        change ContDiffOn ℝ ((I.length:WithTop ENat)+1) (C i) (ball z (2*d))
        rw [e]
        exact c i
      have u' : ContDiffOn ℝ ((I.length:WithTop ENat)+1) u Ω := by
        change ContDiffOn ℝ ((I.length:WithTop ENat)+1) u (ball z (2*d))
        rw [e]
        exact uC
      have v₁ : ContDiffOn ℝ 1 v Ω := actualGraph_original_axis_word_regular Ω I u 1 u'
      have C₁ (i : Ix3) : ContDiffOn ℝ 1 (C' i) Ω :=
        actualGraph_original_affine_lower_regular Ω I A C u 1 a' c' u' i
      have ww := actualGraph_original_affine_all_word_weak Ω I A C u a' c' u' weak
      have w (φ : SpaceModel→ℝ) (hφ : SmoothLocalTest ⟨ball z d,isOpen_ball⟩ φ) :
          (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow A C' v i y)
            (fun _=>0) φ x)=0 :=
        ww φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans (ball_subset_ball (by linarith only [hd]))⟩
      obtain ⟨s,hs,⟨α,B,α₀,α₁,B₀,H⟩,_⟩ :=
        actualGraph_local_affine_original_graph_C1_H2 z d ell hd he A C' v
          (fun i j=>(a' i j).of_le (le_add_of_nonneg_left bot_le)) C₁ v₁ E w
      let R := min (s/4) (1/2)
      have hR : 0<R := lt_min (by positivity) (by norm_num)
      have sR : R<s/2 := (min_le_left _ _).trans_lt (by linarith only [hs])
      have S : closedBall z R⊆ball z (s/2) := closedBall_subset_ball sR
      obtain ⟨C₀,c₀,C⟩ := actualGraph_actual_Holder_slope_abs_price z R α B hR
        (min_le_right _ _) α₀ B₀ (actualGraphAxisDerivative k v)
        (fun x hx y hy=>H x (S hx) y (S hy) k)
      exact ⟨R,hR,α,C₀,α₀,α₁,c₀,C⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_affine_common_top_Holder