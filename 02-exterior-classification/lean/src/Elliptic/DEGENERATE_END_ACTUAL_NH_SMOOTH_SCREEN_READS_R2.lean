import TOD4_DEGENERATE_END_ACTUAL_NH_SMOOTH_STATIONARY_FIELDS
import TOD4_DEGENERATE_END_ACTUAL_NH_TRUE_SCREEN_MAXWELL_CONSERVATION_R2
import TOD4_DEGENERATE_END_ACTUAL_NH_NATIVE_RADIAL_TIME_RICCI_R3

/-! Genuine regularity of the auxiliary screen contractions of
the same limiting metric and Maxwell field. They therefore
may be differentiated before restricting to the sheet. -/
namespace EMClassification.Tod4.ActualSmoothNHWrittenData
open Set Filter Function Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
variable {U : Set SpaceTimeModel} (P : ActualSmoothNHWrittenData U)

theorem screen_entries_smooth (i j : Fin 2) : ContDiffOn ℝ ∞ (fun x=>actualNHScreenCov P.a P.b P.c x i j) U := by
  fin_cases i <;> fin_cases j <;> first | exact P.aC | exact P.bC | exact P.cC

theorem screen_volume_smooth : ContDiffOn ℝ ∞ (actualNHScreenDensity P.a P.b P.c) U := by
  have D : ContDiffOn ℝ ∞ (fun x=>gncScreenDet (P.a x) (P.b x) (P.c x)) U :=
    (P.aC.mul P.cC).sub (P.bC.pow 2)
  exact D.sqrt (fun x X=>(P.positive x X).ne')

theorem screen_inverse_entries_smooth (i j : Fin 2) : ContDiffOn ℝ ∞ (fun x=>actualNHScreenInverse P.a P.b P.c x i j) U := by
  have D : ContDiffOn ℝ ∞ (fun x=>gncScreenDet (P.a x) (P.b x) (P.c x)) U :=
    (P.aC.mul P.cC).sub (P.bC.pow 2)
  have d := fun x X=>(P.positive x X).ne'
  fin_cases i <;> fin_cases j <;>
    first
    | exact P.aC.div D d
    | exact P.cC.div D d
    | exact P.bC.neg.div D d

theorem screen_magnetic_scalar_smooth :
    ContDiffOn ℝ ∞ (actualNHScreenPhysicalMagnetism P.a P.b P.c P.ζ) U :=
  P.ζC.div P.screen_volume_smooth (fun x X=>(Real.sqrt_pos.mpr (P.positive x X)).ne')

theorem screen_h_smooth (i : Fin 2) : ContDiffOn ℝ ∞ (actualNHScreenOneForm P.h₁ P.h₂ i) U := by
  fin_cases i
  · exact P.h₁C
  · exact P.h₂C

theorem screen_h_raised_smooth (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun x=>actualNHScreenRaisedH P.h₁ P.h₂ P.a P.b P.c x i) U :=
  ((P.screen_inverse_entries_smooth i 0).mul P.h₁C).add
    ((P.screen_inverse_entries_smooth i 1).mul P.h₂C)

theorem screen_h_norm_smooth :
    ContDiffOn ℝ ∞ (actualNHScreenNormSquared P.h₁ P.h₂ P.a P.b P.c) U := by
  have D (i j : Fin 2) : ContDiffOn ℝ ∞ (fun x=>actualNHScreenInverse P.a P.b P.c x i j*
      actualNHScreenOneForm P.h₁ P.h₂ i x*actualNHScreenOneForm P.h₁ P.h₂ j x) U :=
    ((P.screen_inverse_entries_smooth i j).mul (P.screen_h_smooth i)).mul (P.screen_h_smooth j)
  unfold actualNHScreenNormSquared
  simp only [Fin.sum_univ_two]
  exact ((D 0 0).add (D 0 1)).add ((D 1 0).add (D 1 1))

theorem screen_connection_smooth (o : IsOpen U) (k i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x=>actualNHScreenChristoffel P.a P.b P.c x k i j) U := by
  have D (p q : Fin 2) (l : Ix4) := actual_chartPartial_smoothCoefficients
    (fun z=>actualNHScreenCov P.a P.b P.c z p q) U o (P.screen_entries_smooth p q) l
  have L (l : Fin 2) : ContDiffOn ℝ ∞
      (fun x=>actualNHActualScreenLowerConnection P.a P.b P.c x l i j) U :=
    ((D l j (actualNHScreenIx i)).add (D l i (actualNHScreenIx j))).sub (D i j (actualNHScreenIx l))
  unfold actualNHScreenChristoffel
  simp only [Fin.sum_univ_two]
  exact (((P.screen_inverse_entries_smooth k 0).mul (L 0)).add
    ((P.screen_inverse_entries_smooth k 1).mul (L 1))).div contDiffOn_const (fun _ _=>by norm_num)

theorem screen_symmetric_h_derivative_smooth (o : IsOpen U) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x=>actualNHScreenSymmetricCovDerivative P.h₁ P.h₂ P.a P.b P.c x i j) U := by
  have D (p q : Fin 2) := actual_chartPartial_smoothCoefficients
    (actualNHScreenOneForm P.h₁ P.h₂ p) U o (P.screen_h_smooth p) (actualNHScreenIx q)
  have K (k : Fin 2) := (P.screen_connection_smooth o k i j).mul (P.screen_h_smooth k)
  unfold actualNHScreenSymmetricCovDerivative
  simp only [Fin.sum_univ_two]
  exact (((D j i).add (D i j)).div contDiffOn_const (fun _ _=>by norm_num)).sub ((K 0).add (K 1))

theorem weighted_radial_Maxwell_coefficient_smooth (o : IsOpen U) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun y=>actualNHScreenDensity P.a P.b P.c y*
      actualNHScreenRadialMaxwellCoefficient P.h₁ P.h₂ P.a P.b P.c P.ψ P.ζ y i) U := by
  have D (j : Fin 2) := (P.screen_inverse_entries_smooth i j).mul
    (actual_chartPartial_smoothCoefficients P.ψ U o P.ψC (actualNHScreenIx j))
  have B (j k : Fin 2) : ContDiffOn ℝ ∞ (fun x=>actualNHScreenMagnetic P.ζ x j k) U := by
    fin_cases j <;> fin_cases k <;>
      first | exact P.ζC | exact P.ζC.neg | exact (contDiffOn_const (c:=(0:ℝ)))
  have K (j k : Fin 2) := ((P.screen_h_raised_smooth j).mul (P.screen_inverse_entries_smooth i k)).mul (B j k)
  unfold actualNHScreenRadialMaxwellCoefficient
  simp only [Fin.sum_univ_two]
  exact P.screen_volume_smooth.mul ((((P.ψC.mul (P.screen_h_raised_smooth i)).sub ((D 0).add (D 1))).sub
    (((K 0 0).add (K 0 1)).add ((K 1 0).add (K 1 1)))))

end
end EMClassification.Tod4.ActualSmoothNHWrittenData

#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.screen_entries_smooth
#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.screen_volume_smooth
#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.screen_inverse_entries_smooth
#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.screen_magnetic_scalar_smooth
#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.screen_h_smooth
#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.screen_h_raised_smooth
#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.screen_h_norm_smooth
#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.screen_connection_smooth
#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.screen_symmetric_h_derivative_smooth
#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.weighted_radial_Maxwell_coefficient_smooth
