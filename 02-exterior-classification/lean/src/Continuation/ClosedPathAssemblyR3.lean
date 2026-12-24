import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TWO_WAY_FILLED_PHYSICAL_PATHS_PAY_ONE_NORMALIZED_HEIGHT_BOUND_OVER_THE_ENTIRE_SHIFT_HOMOTOPY_R4

namespace EMClassification.Tod4
open Set Function Filter
open scoped Topology Manifold ContDiff
noncomputable section

section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
variable (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B)
  (Z : (x : B)→ActualFillingWrittenVector x)

def c30rLead14_shiftFilledEvent (δ : ℝ) (p : ℝ×B) : ℝ×B := (p.1+δ,p.2)

theorem c30rLead14_actual_filled_path_piece_time_translation
    {p q : ℝ×B} {s : ℝ} (δ : ℝ) (P : actualFillingOriginalSplitPiece A h Z s p q) :
    actualFillingOriginalSplitPiece A h Z s
      (c30rLead14_shiftFilledEvent δ p) (c30rLead14_shiftFilledEvent δ q) := by
  obtain ⟨t,x,ep,eq,tc,xc,D⟩ := P
  refine ⟨fun y=>t y+δ,x,congrArg (c30rLead14_shiftFilledEvent δ) ep,
    congrArg (c30rLead14_shiftFilledEvent δ) eq,tc.add continuousOn_const,xc,?_⟩
  intro y Y
  obtain ⟨td,xd,vel⟩ := D y Y
  simp only [show deriv (fun r=>t r+δ) y=deriv t y from (td.hasDerivAt.add_const δ).deriv]
  exact ⟨td.add_const δ,xd,vel⟩

theorem c30rLead14_actual_filled_path_chain_time_translation
    {p q : ℝ×B} {s : ℝ} (δ : ℝ)
    (P : Relation.TransGen (actualFillingOriginalSplitPiece A h Z s) p q) :
    Relation.TransGen (actualFillingOriginalSplitPiece A h Z s)
      (c30rLead14_shiftFilledEvent δ p) (c30rLead14_shiftFilledEvent δ q) := by
  induction P with
  | single p => exact Relation.TransGen.single (c30rLead14_actual_filled_path_piece_time_translation A h Z δ p)
  | tail _ p ih => exact ih.tail (c30rLead14_actual_filled_path_piece_time_translation A h Z δ p)

theorem c30rLead14_actual_timelike_reference_orbit_supplies_waiting
    (x : B) (a b : ℝ) (p : a<b)
    (T : filledADMShiftPair (A x) (h x) (Z x) 1 (1,0) (1,0)<0) :
    actualFillingOriginalSplitPiece A h Z 1 (a,x) (b,x) := by
  let d := b-a
  let F := fun s : ℝ=>a+d*s
  have d0 : 0<d := sub_pos.mpr p
  have J (s : ℝ) : HasDerivAt F d s := by
    convert ((hasDerivAt_id' s).const_mul d).const_add a using 1 <;> simp
  refine ⟨F,fun _=>x,by simp [F],by simp [F,d],?_,continuousOn_const,?_⟩
  · exact (continuous_iff_continuousAt.mpr (fun y=>(J y).continuousAt)).continuousOn
  · intro s _
    refine ⟨(J s).differentiableAt,mdifferentiableAt_const,?_⟩
    dsimp only
    rw [(J s).deriv]
    have c0 : mfderiv RModel CutModel (fun _ : ℝ=>x) s (show ℝ from 1)=(0:SpaceModel) := by
      rw [mfderiv_const]
      change (0 : ℝ→L[ℝ]SpaceModel) 1=0
      exact zero_apply _
    rw [c0]
    refine ⟨d0,?_⟩
    have G : filledADMShiftPair (A x) (h x) (Z x) 1 (d,0) (d,0)=
        d^2*filledADMShiftPair (A x) (h x) (Z x) 1 (1,0) (1,0) := by
      simp only [filledADMShiftPair,one_mul,zero_add,one_smul,
        map_smul,_root_.smul_apply,smul_eq_mul]
      ring
    change filledADMShiftPair (E:=SpaceModel) (A x) (h x) (Z x) 1 (d,0) (d,0)<0
    exact G.symm ▸ mul_neg_of_pos_of_neg (sq_pos_of_pos d0) T

def C30RLead14ActualFilledCorePaths (x₀ : B) (K : Set B) (C : ℝ) : Prop :=
  ∀ x∈K,
  Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (-C,x₀) (0,x) ∧
  Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (0,x) (C,x₀)

theorem c30rLead14_actual_reference_wait_extends_the_same_physical_path_book
    (x₀ : B) (K : Set B) (C D : ℝ) (p : C≤D)
    (T : filledADMShiftPair (A x₀) (h x₀) (Z x₀) 1 (1,0) (1,0)<0)
    (P : C30RLead14ActualFilledCorePaths A h Z x₀ K C) :
    C30RLead14ActualFilledCorePaths A h Z x₀ K D := by
  rcases p.eq_or_lt with E | E
  · rwa [←E]
  · intro x X
    have w := c30rLead14_actual_timelike_reference_orbit_supplies_waiting A h Z x₀ (-D) (-C)
      (neg_lt_neg E) T
    have v := c30rLead14_actual_timelike_reference_orbit_supplies_waiting A h Z x₀ C D E T
    exact ⟨(Relation.TransGen.single w).trans (P x X).1,(P x X).2.tail v⟩

/-- Connect the old second copy through one actual outer join. No
uniform timelike stationary vector in either compact core is used. -/
theorem c30rLead14_the_actual_outer_join_carries_the_core_paths_to_both_copies
    (x₁ x₂ : B) (K₁ K₂ : Set B) (C d : ℝ) (d0 : 0≤d)
    (T : filledADMShiftPair (A x₁) (h x₁) (Z x₁) 1 (1,0) (1,0)<0)
    (P₁ : C30RLead14ActualFilledCorePaths A h Z x₁ K₁ C)
    (P₂ : C30RLead14ActualFilledCorePaths A h Z x₂ K₂ C)
    (forward : Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (0,x₁) (d,x₂))
    (back : Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (0,x₂) (d,x₁)) :
    C30RLead14ActualFilledCorePaths A h Z x₁ (K₁∪K₂) (C+d) := by
  intro y Y
  rcases Y with Y | Y
  · exact c30rLead14_actual_reference_wait_extends_the_same_physical_path_book A h Z x₁ K₁ C (C+d)
      (by linarith only [d0]) T P₁ y Y
  · have F := c30rLead14_actual_filled_path_chain_time_translation A h Z (-(C+d)) forward
    have B := c30rLead14_actual_filled_path_chain_time_translation A h Z C back
    have ef : d + -(C+d) = -C := by ring
    simp only [c30rLead14_shiftFilledEvent,zero_add,ef,add_comm d C] at F B
    exact ⟨F.trans (P₂ y Y).1,(P₂ y Y).2.trans B⟩

/-- Actual radial pieces only have to reach the genuine retained core.
Concatenation, translation, and legal waiting produce all two-way
filling paths with one bound. -/
theorem c30rLead14_actual_closed_collar_paths_complete_the_native_filling_path_book
    (x₀ : B) (K : Set B) (C D : ℝ) (D0 : 0≤D)
    (T : filledADMShiftPair (A x₀) (h x₀) (Z x₀) 1 (1,0) (1,0)<0)
    (P : C30RLead14ActualFilledCorePaths A h Z x₀ K C)
    (collars : ∀ y, y∈K ∨ ∃ (d : ℝ) (u v : B),0≤d∧d≤D∧u∈K∧v∈K ∧
      Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (-d,u) (0,y) ∧
      Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (0,y) (d,v)) :
    C30RLead14ActualFilledCorePaths A h Z x₀ univ (C+D) := by
  intro y _
  rcases collars y with Y | ⟨d,u,v,d0,dD,uK,vK,into,out⟩
  · exact c30rLead14_actual_reference_wait_extends_the_same_physical_path_book A h Z x₀ K C (C+D)
      (by linarith only [D0]) T P y Y
  · have F := c30rLead14_actual_filled_path_chain_time_translation A h Z (-d) (P u uK).1
    have B := c30rLead14_actual_filled_path_chain_time_translation A h Z d (P v vK).2
    have ef : -C + -d= -(C+d) := by ring
    simp only [c30rLead14_shiftFilledEvent,zero_add,ef] at F B
    have core : C30RLead14ActualFilledCorePaths A h Z x₀ {y} (C+d) := by
      intro z Z'
      have e : z=y := mem_singleton_iff.mp Z'
      subst z
      exact ⟨F.trans into,out.trans B⟩
    exact c30rLead14_actual_reference_wait_extends_the_same_physical_path_book A h Z x₀ {y} (C+d) (C+D)
      (by linarith only [dD]) T core y (mem_singleton y)

set_option maxHeartbeats 0 in
/-- The closed filling height estimate consumes the real two cores,
the same outer join and actual one-way radial pieces in both directions,
rather than requiring a pre-constructed global two-way curve system. -/
theorem c30rLead14_same_closed_filling_core_join_and_real_radial_pieces_pay_height
    (x₁ x₂ : B) (K₁ K₂ : Set B) (C d D S : ℝ)
    (d0 : 0≤d) (D0 : 0≤D) (S0 : 0≤S)
    (T : filledADMShiftPair (A x₁) (h x₁) (Z x₁) 1 (1,0) (1,0)<0)
    (P₁ : C30RLead14ActualFilledCorePaths A h Z x₁ K₁ C)
    (P₂ : C30RLead14ActualFilledCorePaths A h Z x₂ K₂ C)
    (forward : Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (0,x₁) (d,x₂))
    (back : Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (0,x₂) (d,x₁))
    (collars : ∀ y,y∈K₁∪K₂ ∨ ∃ (l : ℝ) (u v : B),0≤l∧l≤D∧u∈K₁∪K₂∧v∈K₁∪K₂ ∧
      Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (-l,u) (0,y) ∧
      Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (0,y) (l,v))
    (AP : ∀ x,0<A x) (HP : ∀ x w,0≤h x w w)
    (ZP : ∀ x,h x (Z x) (Z x)≤S^2*(A x)^2) :
    ∀ s∈Icc (0:ℝ) 1,∀ u : B→ℝ,ContMDiff CutModel RModel 1 u→u x₁=0→
      (∀ (x : B) (t : ℝ) (v : ActualFillingWrittenVector x),0<t→
        filledADMShiftPair (A x) (h x) (Z x) s (t,v) (t,v)<0→
        0<t-actualStationaryRealTangent (mfderiv CutModel RModel u x v)) →
      ∀ x,|u x|≤4*(1+S)*(|-(C+d+D)|+|C+d+D|) := by
  have paths := c30rLead14_the_actual_outer_join_carries_the_core_paths_to_both_copies A h Z
    x₁ x₂ K₁ K₂ C d d0 T P₁ P₂ forward back
  have all := c30rLead14_actual_closed_collar_paths_complete_the_native_filling_path_book A h Z
    x₁ (K₁∪K₂) (C+d) D D0 T paths collars
  exact actualFilling_the_true_split_path_clock_bounds_every_same_normalized_spacelike_graph_of_the_whole_shift_homotopy
    A h Z S S0 AP HP ZP x₁ (-(C+d+D)) (C+d+D) (fun x=>all x (mem_univ x))

end
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_same_closed_filling_core_join_and_real_radial_pieces_pay_height
