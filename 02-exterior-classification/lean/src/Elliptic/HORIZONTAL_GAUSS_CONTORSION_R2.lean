import TOD4_HORIZONTAL_CONTACT_SLOT_R3
import TOD4_HORIZONTAL_AMBIENT_KOSZUL_R2

/-! C30R (gaussh), the three-dimensional frame contractions of
horizontal torsion. The retained bracket term and the antisymmetric
normal derivative are computed in the same positively oriented frame. -/
namespace EMClassification.Tod4
open Tod3.PairedGeometry
open scoped BigOperators
noncomputable section

def horizontalCurvatureMatrix (c : V3) : M3 :=
  ![![0,c 2,-c 1],![-c 2,0,c 0],![c 1,-c 0,0]]

def horizontalContorsionSlot (X c : V3) (i j k : Ix3) : ℝ :=
  let Ω := horizontalCurvatureMatrix c
  (Ω i j*X k-Ω j k*X i+Ω k i*X j)/2

theorem actualHorizontalContorsion_traces (X c : V3) (k : Ix3) :
    (∑ i : Ix3,horizontalContorsionSlot X c i i k)=cross3 X c k ∧
    (∑ i : Ix3,horizontalContorsionSlot X c i k i)=-(cross3 X c k) := by
  fin_cases k <;> constructor <;>
    simp [Fin.sum_univ_succ,horizontalContorsionSlot,horizontalCurvatureMatrix,cross3] <;> ring

theorem actualHorizontalContorsion_doubleProduct (X c : V3) :
    (∑ i : Ix3,∑ j : Ix3,∑ k : Ix3,
      (horizontalContorsionSlot X c j j k*horizontalContorsionSlot X c i k i -
        horizontalContorsionSlot X c i j k*horizontalContorsionSlot X c j k i)) =
      (dot3 X c)^2/2 := by
  simp [Fin.sum_univ_succ,horizontalContorsionSlot,horizontalCurvatureMatrix,dot3]
  ring

theorem actualHorizontalNormalSquare (K : M3) (N : ℝ) (c : V3)
    (hK : ∀ i j,K i j=K j i) :
    let A := fun i j => K i j+(N/2)*horizontalCurvatureMatrix c i j
    (∑ i : Ix3,∑ j : Ix3,A i j*A j i)=matrixSq K-N^2*sq3 c/2 := by
  dsimp only
  simp [Fin.sum_univ_succ,horizontalCurvatureMatrix,matrixSq,matrixDot,sq3,dot3]
  rw [hK 1 0,hK 2 0,hK 2 1]
  ring

theorem actualHorizontalGauss_bracketRead (c U : V3) :
    -(∑ i : Ix3,∑ j : Ix3,
      horizontalCurvatureMatrix c i j * (-horizontalCurvatureMatrix U i j)) =
      2*dot3 c U := by
  simp [Fin.sum_univ_succ,horizontalCurvatureMatrix,dot3]
  ring

theorem actualHorizontalGauss_scalar_receipt
    (Rh trK N S divZ twoG : ℝ) (K : M3) (X c E B U : V3)
    (hG : twoG = 2*(sq3 E+sq3 B+S))
    (hR : twoG = Rh+2*divZ+(dot3 X c)^2/2+trK^2-
      (matrixSq K-N^2*sq3 c/2)+2*dot3 c U) :
    Rh/2 = sq3 E+sq3 B+S+(matrixSq K-trK^2)/2-divZ-
      (N^2*sq3 c+(dot3 X c)^2)/4-dot3 c U := by
  rw [hG] at hR
  linarith only [hR]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontalContorsion_traces
#print axioms EMClassification.Tod4.actualHorizontalContorsion_doubleProduct
#print axioms EMClassification.Tod4.actualHorizontalNormalSquare
#print axioms EMClassification.Tod4.actualHorizontalGauss_bracketRead
#print axioms EMClassification.Tod4.actualHorizontalGauss_scalar_receipt