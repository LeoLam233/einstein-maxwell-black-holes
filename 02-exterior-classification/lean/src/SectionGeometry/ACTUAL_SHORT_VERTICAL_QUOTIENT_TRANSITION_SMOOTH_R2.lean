import TOD4_S1_ACTUAL_SHORT_VERTICAL_TRANSVERSAL_OPEN_CHART_R2
import TOD4_S1_ACTUAL_TEMPORAL_VERTICAL_TRUE_FIXED_TIME_MOVES_R5

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- An actual fixed-time move takes one representative into the
other larger flow room. The local change of transverse coordinates
is exactly its second inverse-room coordinate. There is no need to
extend either flow room to a global action or identify different
ambient points only because their coordinates happen to agree. -/
theorem actualS1_true_short_quotient_transition_has_smooth_room_read
    {Q : Type*} (π : SpaceTimeModel→Q)
    (e f : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel)
    (z : SpaceModel) (t s : ℝ)
    (a : SpaceTimeModel→SpaceTimeModel)
    (eS : ContDiffAt ℝ ∞ e (t,z))
    (aS : ContDiffAt ℝ ∞ a (e (t,z)))
    (fS : ContDiffAt ℝ ∞ f.symm (a (e (t,z))))
    (I : Set ℝ) (W : Set SpaceModel) (Io : IsOpen I) (Wo : IsOpen W)
    (J : a (e (t,z))∈f.target)
    (Jf : f.symm (a (e (t,z)))∈I×ˢ W)
    (same : ∀ r∈I,∀ y∈W,π (f (r,y))=π (f (s,y)))
    (move : ∀ᶠ y in 𝓝 z,π (a (e (t,y)))=π (e (t,y))) :
    let F := fun y=>(f.symm (a (e (t,y)))).2
    ContDiffAt ℝ ∞ F z ∧
      ∀ᶠ y in 𝓝 z,F y∈W ∧ π (f (s,F y))=π (e (t,y)) := by
  intro F
  let A : SpaceModel→SpaceTimeModel := fun y=>a (e (t,y))
  let B : SpaceModel→ℝ×SpaceModel := fun y=>f.symm (A y)
  have Areg : ContDiffAt ℝ ∞ A z := aS.comp z (eS.comp z (contDiffAt_const.prodMk contDiffAt_id))
  have Breg : ContDiffAt ℝ ∞ B z := fS.comp z Areg
  refine ⟨Breg.snd,?_⟩
  filter_upwards [move,Breg.continuousAt.tendsto.eventually ((Io.prod Wo).eventually_mem Jf),
    Areg.continuousAt.tendsto.eventually (f.open_target.eventually_mem J)] with y M D Y
  refine ⟨D.2,?_⟩
  have E : f ((B y).1,F y)=A y := by
    change f (f.symm (A y))=A y
    exact f.right_inv Y
  calc
    _ = π (f ((B y).1,F y)) := (same (B y).1 D.1 (F y) D.2).symm
    _ = π (A y) := congrArg π E
    _ = π (e (t,y)) := M

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_short_quotient_transition_has_smooth_room_read