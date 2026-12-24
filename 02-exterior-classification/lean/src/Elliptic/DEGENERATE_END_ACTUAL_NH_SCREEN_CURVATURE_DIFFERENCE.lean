import TOD4_DEGENERATE_END_ACTUAL_NH_SCREEN_CONNECTION_DIFFERENCE_R2

/-! The curvature difference of the two actual oriented
Levi-Civita connections is the exterior derivative of the
same globally compatible difference one-form in the screen.
This reads the actual scalar SO(2) curvature slot. -/
namespace EMClassification.Tod4
open Set Matrix
noncomputable section

abbrev ActualNHScreenCoord := Fin 2→ℝ

def actualNHScreenAxis (i : Fin 2) : ActualNHScreenCoord :=
  fun j=>if i=j then 1 else 0

def actualNHScreenConnectionRead
    (A : Fin 2→ActualNHScreenCoord→ActualNHScreenRotationMatrix) (i : Fin 2) :
    ActualNHScreenCoord→ℝ := fun x=>A i x 1 0

def actualNHScreenCurvatureRead
    (A : Fin 2→ActualNHScreenCoord→ActualNHScreenRotationMatrix) (x : ActualNHScreenCoord) : ℝ :=
    fderiv ℝ (actualNHScreenConnectionRead A 1) x (actualNHScreenAxis 0)-
    fderiv ℝ (actualNHScreenConnectionRead A 0) x (actualNHScreenAxis 1)+
    (A 0 x*A 1 x-A 1 x*A 0 x) 1 0

def actualNHScreenConnectionDifferenceForm
    (A B : Fin 2→ActualNHScreenCoord→ActualNHScreenRotationMatrix) (i : Fin 2) :
    ActualNHScreenCoord→ℝ :=
    fun x=>actualNHScreenConnectionRead A i x-actualNHScreenConnectionRead B i x

def actualNHScreenExteriorDifferenceRead
    (A B : Fin 2→ActualNHScreenCoord→ActualNHScreenRotationMatrix) (x : ActualNHScreenCoord) : ℝ :=
    fderiv ℝ (actualNHScreenConnectionDifferenceForm A B 1) x (actualNHScreenAxis 0)-
    fderiv ℝ (actualNHScreenConnectionDifferenceForm A B 0) x (actualNHScreenAxis 1)

theorem actualNH_same_screen_curvature_difference_is_exact
    (A B : Fin 2→ActualNHScreenCoord→ActualNHScreenRotationMatrix) (x : ActualNHScreenCoord)
    (a : ∀ i,DifferentiableAt ℝ (actualNHScreenConnectionRead A i) x)
    (b : ∀ i,DifferentiableAt ℝ (actualNHScreenConnectionRead B i) x)
    (aS : ∀ i k j,A i x k j= -A i x j k)
    (bS : ∀ i k j,B i x k j= -B i x j k) :
    actualNHScreenCurvatureRead A x-actualNHScreenCurvatureRead B x=
      actualNHScreenExteriorDifferenceRead A B x := by
  have ac := actualNH_same_screen_connection_matrices_commute (A 0 x) (A 1 x) (aS 0) (aS 1)
  have bc := actualNH_same_screen_connection_matrices_commute (B 0 x) (B 1 x) (bS 0) (bS 1)
  unfold actualNHScreenCurvatureRead actualNHScreenExteriorDifferenceRead actualNHScreenConnectionDifferenceForm
  rw [ac,bc,sub_self,sub_self,
    fderiv_fun_sub (a 1) (b 1),fderiv_fun_sub (a 0) (b 0)]
  simp only [Matrix.zero_apply,add_zero,_root_.sub_apply]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_screen_curvature_difference_is_exact
