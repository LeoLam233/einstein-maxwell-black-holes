import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.FieldSimp

namespace EMClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the true null metric pairing annihilates the height graph and is
nonzero on the same vertical, its normalized pairing is exactly the
graph flux covector. -/
theorem nullFlux_covector_graph (grad : E →L[ℝ] ℝ) (pair : ℝ × E →L[ℝ] ℝ)
    (hgraph : ∀ w, pair (grad w,w) = 0)
    (hvert : pair (1,0) ≠ 0) (v : ℝ × E) :
    pair v / pair (1,0) = v.1 - grad v.2 := by
  have he : (v.1-grad v.2) • ((1:ℝ),(0:E)) + (grad v.2,v.2) = v := by
    refine Prod.ext ?_ ?_
    · change (v.1-grad v.2)*1+grad v.2 = v.1
      rw [mul_one,sub_add_cancel]
    · change (v.1-grad v.2) • (0:E) + v.2 = v.2
      rw [smul_zero,zero_add]
  have hp := congrArg pair he
  rw [map_add,map_smul,hgraph,add_zero,smul_eq_mul] at hp
  exact (div_eq_iff hvert).2 hp.symm

end EMClassification
#print axioms EMClassification.nullFlux_covector_graph
