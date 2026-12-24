import TOD4_S1_ACTUAL_SAME_VERTICAL_CUT_LOCAL_COORIENTATION_R2
import TOD4_S1_ACTUAL_ORIGINAL_COORIENTED_CUT_OPEN_SEPARATION_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Two true defining charts agree on the future side. Read the second
in the first actual transverse room; its derivative in that room
is the same physical positive conormal evaluated on the first
future column. -/
theorem actualS1_same_two_native_rooms_have_same_sign_germ
    (e : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel)
    (z : SpaceModel) (Z : ((0:ℝ),z)∈e.source)
    (d : SpaceTimeModel→ℝ) (ES : ContDiffAt ℝ 1 e (0,z))
    (DS : ContDiffAt ℝ 1 d (e (0,z)))
    (L : (ℝ×SpaceModel)→L[ℝ]SpaceTimeModel) (E : HasFDerivAt e L (0,z))
    (positive : 0<fderiv ℝ d (e (0,z)) (L ((1:ℝ),0)))
    (shared : ∀ᶠ w in 𝓝 z,d (e (0,w))=0) :
    ∀ᶠ y in 𝓝 (e (0,z)),(0<(e.symm y).1↔0<d y) ∧ ((e.symm y).1<0↔d y<0) := by
  have A := DS.comp (0,z) ES
  have D := ((DS.differentiableAt one_ne_zero).hasFDerivAt.comp (0,z) E).fderiv
  have Q : 0<fderiv ℝ (d∘e) (0,z) ((1:ℝ),0) := by rw [D]; exact positive
  have P := actualS1_same_vertical_defining_function_has_exact_local_signs (d∘e) z A Q shared
  have O := e.open_target.eventually_mem (e.map_source Z)
  have C : ContinuousAt e.symm (e (0,z)) :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source Z))
  have T : Tendsto e.symm (𝓝 (e (0,z))) (𝓝 ((0:ℝ),z)) := by
    simpa only [e.left_inv Z] using C.tendsto
  filter_upwards [T.eventually P,O] with y Y I
  change (0<d (e (e.symm y))↔0<(e.symm y).1) ∧
    (d (e (e.symm y))<0↔(e.symm y).1<0) at Y
  rw [e.right_inv I] at Y
  exact ⟨Y.1.symm,Y.2.symm⟩

/-- Exact defining charts are needed only along the old cut; all
other points have a constant chart on the open complement.
This creates the actual cover for the old cut's jump. -/
theorem actualS1_actual_cooriented_cover_from_native_cut_rooms
    {X : Type*} [TopologicalSpace X] (S : Set X) (Sc : IsClosed S)
    (U : S→Set X) (Uo : ∀ x,IsOpen (U x)) (Ux : ∀ x,x.val∈U x)
    (d : S→X→ℝ) (Dc : ∀ x,ContinuousOn (d x) (U x))
    (Z : ∀ i x,x∈U i→(x∈S↔d i x=0))
    (side : ∀ i j x,x∈U i∩U j→x∈S→
      ∀ᶠ y in 𝓝 x,(0<d i y↔0<d j y)) :
    Nonempty (ActualS1OriginalCoorientedCutCharts X S) := by
  classical
  let V (x : X) := if h : x∈S then U ⟨x,h⟩ else Sᶜ
  let f (x : X) : X→ℝ := if h : x∈S then d ⟨x,h⟩ else fun _=>1
  refine ⟨⟨V,?_,?_,f,?_,?_,?_⟩⟩
  · intro x
    by_cases X : x∈S
    · simp only [V,dite_eq_left X]
      exact Uo ⟨x,X⟩
    · simp only [V,dite_eq_right X]
      exact Sc.isOpen_compl
  · intro x
    by_cases X : x∈S
    · simp only [V,dite_eq_left X]
      exact Ux ⟨x,X⟩
    · simp only [V,dite_eq_right X]
      exact X
  · intro x
    by_cases X : x∈S
    · simp only [V,f,dite_eq_left X]
      exact Dc ⟨x,X⟩
    · simp only [V,f,dite_eq_right X]
      exact continuousOn_const
  · intro i x D
    by_cases I : i∈S
    · simp only [f,dite_eq_left I]
      apply Z ⟨i,I⟩ x
      simpa only [V,dite_eq_left I] using D
    · have N : x∉S := by simpa only [V,dite_eq_right I,mem_compl_iff] using D
      simp [f,I,N]
  · intro i j x R X
    have I : i∈S := by
      by_contra N
      exact (show x∉S by simpa only [V,dite_eq_right N,mem_compl_iff] using R.1) X
    have J : j∈S := by
      by_contra N
      exact (show x∉S by simpa only [V,dite_eq_right N,mem_compl_iff] using R.2) X
    simpa only [f,dite_eq_left I,dite_eq_left J] using
      side ⟨i,I⟩ ⟨j,J⟩ x (by simpa only [V,dite_eq_left I,dite_eq_left J] using R) X

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_two_native_rooms_have_same_sign_germ
#print axioms EMClassification.Tod4.actualS1_actual_cooriented_cover_from_native_cut_rooms
