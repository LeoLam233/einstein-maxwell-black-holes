import TOD4_GRAPH_APPENDIX_ACTUAL_FINITE_JET_PRICES
import TOD4_GRAPH_APPENDIX_ACTUAL_AFFINE_H2_LOCAL_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_ITERATED_AFFINE_REGULARITY_R3
import TOD4_HORIZON_ACTUAL_RAW_LOWER_HOLDER_R4

/-! All actual directional words through any fixed order
form a finite physical family. One common ball and exponent
are chosen for that order, not for the infinite sequence. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphAxisWords : ℕ→Finset (List Ix3)
  | 0=>{[]}
  | n+1=>insert [] ((Finset.univ.product (actualGraphAxisWords n)).image (fun p : Ix3×List Ix3=>p.1::p.2))

theorem actualGraph_axis_words_membership (n : ℕ) (I : List Ix3) :
    I∈actualGraphAxisWords n ↔ I.length≤n := by
  induction n generalizing I with
  | zero => cases I <;> simp [actualGraphAxisWords]
  | succ n ih =>
    cases I with
    | nil => simp [actualGraphAxisWords]
    | cons i I =>
      constructor
      · intro H
        rcases Finset.mem_insert.mp H with h|h
        · cases h
        · rcases Finset.mem_image.mp h with ⟨⟨j,J⟩,m,e⟩
          have hJ : J∈actualGraphAxisWords n := (Finset.mem_product.mp m).2
          have e' : J=I := (List.cons.inj e).2
          rw [e'] at hJ
          exact Nat.succ_le_succ ((ih I).mp hJ)
      · intro H
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,I),?_,rfl⟩)
        exact Finset.mem_product.mpr ⟨Finset.mem_univ i,(ih I).mpr (Nat.le_of_succ_le_succ H)⟩

theorem actualGraph_actual_word_common_local_Holder
    (z : SpaceModel) (t : ℝ) (ht : 0<t) (n : ℕ) (u : SpaceModel→ℝ)
    (E : ∀ I : List Ix3,I.length≤n→∃ R>0,∃ α C : ℝ,0<α ∧ α<1 ∧ 0≤C ∧
      ActualGraphLocalScalarHolderBound (closedBall z R) α C (actualGraphIteratedAxisDerivative I u)) :
    ∃ R>0,R≤t ∧ R≤1/2 ∧ ∃ α C : ℝ,0<α ∧ α<1 ∧ 0≤C ∧
      ∀ I : List Ix3,I.length≤n→ActualGraphLocalScalarHolderBound (closedBall z R) α C
        (actualGraphIteratedAxisDerivative I u) := by
  obtain ⟨R,hR,Rt,R₁,α,C,α₀,α₁,C₀,Q⟩ := actualGraph_finite_common_Holder_on_small_ball z t ht
    (fun I=>actualGraphIteratedAxisDerivative I u) (actualGraphAxisWords n)
    (fun I hi=>E I ((actualGraph_axis_words_membership n I).mp hi))
  exact ⟨R,hR,Rt,R₁,α,C,α₀,α₁,C₀,fun I hi=>Q I ((actualGraph_axis_words_membership n I).mpr hi)⟩

theorem actualGraph_local_C1_gives_one_Holder
    (z : SpaceModel) (d : ℝ) (hd : 0<d) (u : SpaceModel→ℝ)
    (uC : ContDiffOn ℝ 1 u (ball z d)) :
    ∃ R>0,∃ α C : ℝ,0<α ∧ α<1 ∧ 0≤C ∧
      ActualGraphLocalScalarHolderBound (closedBall z R) α C u := by
  let R := min (d/2) (1/2)
  have hR : 0<R := lt_min (half_pos hd) (by norm_num)
  have rd : R<d := (min_le_left _ _).trans_lt (half_lt_self hd)
  obtain ⟨U,_,_,⟨L,hL⟩,_,_,_,localEq⟩ := actualGraph_C1_compact_extension_on_germ z R d hR rd u uC
  obtain ⟨C,C₀,H⟩ := actualGraph_actual_lipschitz_on_closed_ball_Holder z R (min_le_right _ _) U
    (1/2) (by norm_num) (by norm_num) L hL
  exact ⟨R,hR,1/2,C,by norm_num,by norm_num,C₀,
    actualGraph_Holder_local_congr _ _ _ _ _ H (fun x hx=>(localEq x hx).self_of_nhds)⟩

theorem actualGraph_actual_Holder_slope_abs_price
    (z : SpaceModel) (R α B : ℝ) (hR : 0<R) (R₁ : R≤1/2) (hα : 0<α) (B₀ : 0≤B)
    (u : SpaceModel→ℝ)
    (H : ∀ x∈closedBall z R,∀ y∈closedBall z R,|u x-u y|≤B*(dist x y)^α) :
    ∃ C≥0,ActualGraphLocalScalarHolderBound (closedBall z R) α C u := by
  let C := |u z|+B
  have C₀ : 0≤C := add_nonneg (abs_nonneg _) B₀
  refine ⟨C,C₀,?_,?_⟩
  · intro x hx
    have zK : z∈closedBall z R := mem_closedBall_self hR.le
    have e := H x hx z zK
    rw [dist_eq_norm] at e
    have h := actualGraph_compact_ball_diameter_at_most_one z R R₁ x hx z zK
    have p : ‖x-z‖^α≤1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (norm_nonneg _) h hα.le
    calc
      |u x| = |(u x-u z)+u z| := congrArg abs (by ring)
      _ ≤ |u x-u z|+|u z| := abs_add_le _ _
      _ ≤ C := by
        have b := e.trans (mul_le_mul_of_nonneg_left p B₀)
        dsimp only [C]
        linarith only [b]
  · intro x hx y hy
    have E : |u x-u y|≤B*‖x-y‖^α := by simpa only [dist_eq_norm] using H x hx y hy
    exact E.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg (u z)))
        (Real.rpow_nonneg (norm_nonneg _) _))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_axis_words_membership
#print axioms EMClassification.Tod4.actualGraph_actual_word_common_local_Holder
#print axioms EMClassification.Tod4.actualGraph_local_C1_gives_one_Holder
#print axioms EMClassification.Tod4.actualGraph_actual_Holder_slope_abs_price