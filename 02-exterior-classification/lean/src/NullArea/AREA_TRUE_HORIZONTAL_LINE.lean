import NULL_AREA_BASE_COORDINATE_SPLIT_R4

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- Actual graph height along a fixed horizontal direction. The
fundamental theorem of calculus is used in this physical coordinate,
not along a direction chosen to depend measurably on the ray. -/
def nullAreaWrittenAxis (i : Fin 3) : SpaceModel := WithLp.toLp 2 (Pi.single i (1:ℝ))

def nullAreaHorizontalLine (x : SpaceModel) (i : Fin 3) (t : ℝ) : SpaceModel :=
  x+t • nullAreaWrittenAxis i

theorem nullAreaHorizontalLine_lipschitz (x : SpaceModel) (i : Fin 3) :
    LipschitzWith ‖nullAreaWrittenAxis i‖₊ (nullAreaHorizontalLine x i) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm,dist_eq_norm]
  unfold nullAreaHorizontalLine
  rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,mul_comm]
  rfl

theorem nullAreaHorizontalLine_height_lipschitz {S : Set SpaceModel} (x : SpaceModel) (i : Fin 3)
    {b : SpaceModel → ℝ} {K : NNReal} (h : LipschitzOnWith K b S)
    {a c : ℝ} (hS : MapsTo (nullAreaHorizontalLine x i) (Icc a c) S) :
    LipschitzOnWith (K * ‖nullAreaWrittenAxis i‖₊)
      (b ∘ nullAreaHorizontalLine x i) (Icc a c) :=
  h.comp (nullAreaHorizontalLine_lipschitz x i).lipschitzOnWith hS

end
end EMClassification
#print axioms EMClassification.nullAreaHorizontalLine_lipschitz
#print axioms EMClassification.nullAreaHorizontalLine_height_lipschitz
