import TOD6_OTHER_END_ACTUAL_CUT_HIT_CARTESIAN_GRAM
import Mathlib.Analysis.Calculus.ContDiff.Operations
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E V Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The inverse of the same cut tube returns the Cartesian coordinates of the
hit, without making a new choice of cut or endpoint. -/
theorem other_end_same_cut_tube_decodes_hit_coordinates
    (j : E → V) (k : V) (K : OpenPartialHomeomorph (E × ℝ) V)
    (hK : ∀ u, K u = j u.1 + u.2 • k)
    (P : Y → V) (z : Y) (hP : ContDiffAt ℝ 2 P z)
    (x : E) (hx : (x,0) ∈ K.source) (hAt : P z = j x)
    (hI : ContDiffAt ℝ 2 K.symm (P z))
    (hZ : ∀ᶠ y in 𝓝 z, (K.symm (P y)).2 = 0) :
    ∃ X : Y → E, X z = x ∧ ContDiffAt ℝ 2 X z ∧
      (∀ᶠ y in 𝓝 z, P y = j (X y)) := by
  let X := fun y => (K.symm (P y)).1
  have hC : K (x,0) = P z := by rw [hK,hAt]; simp
  have hX : X z = x := by
    change (K.symm (P z)).1 = x
    rw [←hC,K.left_inv hx]
  have hT : P z ∈ K.target := hC ▸ K.map_source hx
  have hNear := hP.continuousAt.eventually_mem (K.open_target.mem_nhds hT)
  refine ⟨X,hX,contDiffAt_fst.comp _ (hI.comp _ hP),?_⟩
  filter_upwards [hNear,hZ] with y hy hY
  have he := K.right_inv hy
  rw [hK,hY,zero_smul,add_zero] at he
  exact he.symm

end
end EMClassification
#print axioms EMClassification.other_end_same_cut_tube_decodes_hit_coordinates

