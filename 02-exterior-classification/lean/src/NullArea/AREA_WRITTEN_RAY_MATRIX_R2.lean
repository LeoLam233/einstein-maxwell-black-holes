import NULL_AREA_FLUX_CANCEL_R2
import GEODESIC_ACTUAL_NORMAL_ENERGY
import NULL_AREA_INVERSE_HEIGHT_COVECTOR_R3

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

/-- Ray differential columns in the written four-dimensional
spacetime chart, with the actual unit-coordinate vertical first. -/
def nullFluxColumns (k v w : SpaceTimeModel) : Ix4 → SpaceTimeModel :=
  ![eAxis 0,k,v,w]

def nullFluxColumnMatrix (k v w : SpaceTimeModel) : Matrix Ix4 Ix4 ℝ :=
  Matrix.of (fun i j => nullFluxColumns k v w j i)

theorem nullFluxColumnMatrix_pair (G : Cov2) (z : SpaceTimeModel)
    (k v w : SpaceTimeModel) (i j : Ix4) :
    ((nullFluxColumnMatrix k v w).transpose * G z * nullFluxColumnMatrix k v w) i j =
    chartB G z (nullFluxColumns k v w i) (nullFluxColumns k v w j) := by
  rw [chartB_eval]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,nullFluxColumnMatrix,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem nullFluxColumnMatrix_gram (G : Cov2) (z : SpaceTimeModel)
    (k v w : SpaceTimeModel) (hs : ∀ a b, chartB G z a b = chartB G z b a)
    (hk : chartB G z k k = 0) (hv : chartB G z k v = 0) (hw : chartB G z k w = 0) :
    let a := chartB G z (eAxis 0) (eAxis 0)
    let b := chartB G z (eAxis 0) k
    let c := chartB G z (eAxis 0) v
    let d := chartB G z (eAxis 0) w
    let j := chartB G z v v
    let h := chartB G z v w
    let l := chartB G z w w
    let W := nullFluxColumnMatrix k v w
    W.transpose * G z * W = !![a,b,c,d; b,0,0,0; c,0,j,h; d,0,h,l] := by
  dsimp only
  ext i j
  rw [nullFluxColumnMatrix_pair]
  fin_cases i <;> fin_cases j <;> simp_all [nullFluxColumns]

end
end EMClassification
#print axioms EMClassification.nullFluxColumnMatrix_pair
#print axioms EMClassification.nullFluxColumnMatrix_gram
