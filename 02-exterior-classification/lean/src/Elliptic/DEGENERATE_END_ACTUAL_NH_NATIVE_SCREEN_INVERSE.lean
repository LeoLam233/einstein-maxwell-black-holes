import TOD4_DEGENERATE_END_ACTUAL_NH_GAUSSIAN_RADIAL_PARTIALS_R3

/-! The native screen and mixed inverse slots of the same
near-horizon field. These identities hold off r=0 and retain
the genuine radial derivative of each Christoffel built from
them. -/
namespace EMClassification.Tod4
open Set Function Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHScreenIx (i : Fin 2) : Ix4 := i.succ.succ

def actualNHScreenCov (a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) :
    Matrix (Fin 2) (Fin 2) ℝ := !![a x,b x;b x,c x]

def actualNHScreenInverse (a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let d := gncScreenDet (a x) (b x) (c x)
  !![c x/d,-b x/d;-b x/d,a x/d]

theorem actualNH_same_written_screen_equals_native_block
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (i j : Fin 2) :
    (fun x=>actualNHTailMetric ellV h₁ h₂ a b c x (actualNHScreenIx i) (actualNHScreenIx j))=
      (fun x=>actualNHScreenCov a b c x i j) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem actualNH_same_written_Gaussian_inverse_screen_block
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : gncScreenDet (a x) (b x) (c x)≠0) (i j : Fin 2) :
    ((actualNHTailMetric ellV h₁ h₂ a b c x)⁻¹) (actualNHScreenIx i) (actualNHScreenIx j)=
      actualNHScreenInverse a b c x i j := by
  have E : (actualNHTailMetric ellV h₁ h₂ a b c x)⁻¹ =
      gncInvMat (axisRead 1 x*(axisRead 1 x*ellV x)) (axisRead 1 x*h₁ x) (axisRead 1 x*h₂ x)
        (a x) (b x) (c x) := gnc_true_matrix_inverse _ _ _ _ _ _ d
  rw [E]
  fin_cases i <;> fin_cases j <;> rfl

theorem actualNH_same_written_Gaussian_mixed_inverse_radial_factor
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : gncScreenDet (a x) (b x) (c x)≠0) (i : Fin 2) :
    ((actualNHTailMetric ellV h₁ h₂ a b c x)⁻¹) 1 (actualNHScreenIx i)=
      -(axisRead 1 x)*(actualNHScreenInverse a b c x i 0*h₁ x+
        actualNHScreenInverse a b c x i 1*h₂ x) := by
  have E : (actualNHTailMetric ellV h₁ h₂ a b c x)⁻¹ =
      gncInvMat (axisRead 1 x*(axisRead 1 x*ellV x)) (axisRead 1 x*h₁ x) (axisRead 1 x*h₂ x)
        (a x) (b x) (c x) := gnc_true_matrix_inverse _ _ _ _ _ _ d
  rw [E]
  let q := axisRead 1 x
  let D := gncScreenDet (a x) (b x) (c x)
  fin_cases i
  · change (b x*(q*h₂ x)-c x*(q*h₁ x))/D=
      -q*(c x/D*h₁ x+(-b x/D)*h₂ x)
    field_simp [show D≠0 from d]
    ring
  · change (b x*(q*h₁ x)-a x*(q*h₂ x))/D=
      -q*((-b x/D)*h₁ x+a x/D*h₂ x)
    field_simp [show D≠0 from d]
    ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_written_screen_equals_native_block
#print axioms EMClassification.Tod4.actualNH_same_written_Gaussian_inverse_screen_block
#print axioms EMClassification.Tod4.actualNH_same_written_Gaussian_mixed_inverse_radial_factor
