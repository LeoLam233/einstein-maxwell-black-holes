import TOD4_DEGENERATE_END_ACTUAL_NH_TRUE_MAXWELL_RAISED_RADIAL_R3

/-! Actual on-horizon stress of the very same limiting Maxwell
form, with its magnetic coefficient divided by the physical
positive screen volume, not by a reference volume. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHScreenDensity (a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) : ℝ :=
  Real.sqrt (gncScreenDet (a x) (b x) (c x))

def actualNHScreenPhysicalMagnetism (a b c ζ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) : ℝ :=
  ζ x/actualNHScreenDensity a b c x

def actualNHScreenElectromagneticPotential (ψ a b c ζ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) : ℝ :=
  (ψ x)^2+(actualNHScreenPhysicalMagnetism a b c ζ x)^2

theorem actualNH_same_screen_magnetic_square_reads_density
    (a b c ζ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (d : 0≤gncScreenDet (a x) (b x) (c x)) :
    (actualNHScreenPhysicalMagnetism a b c ζ x)^2=(ζ x)^2/gncScreenDet (a x) (b x) (c x) := by
  unfold actualNHScreenPhysicalMagnetism actualNHScreenDensity
  rw [div_pow,Real.sq_sqrt d]

theorem actualNH_same_physical_Maxwell_sheet_stress
    (ellV h₁ h₂ a b c ψ ζ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (r : axisRead 1 x=0) (d : 0<gncScreenDet (a x) (b x) (c x)) :
    let g := actualNHTailMetric ellV h₁ h₂ a b c
    let F := actualNHTailMaxwellForm ψ ζ
    let P := actualNHScreenElectromagneticPotential ψ a b c ζ x
    (∀ i j : Fin 2,2*emStress g F x (actualNHScreenIx i) (actualNHScreenIx j)=
      P*actualNHScreenCov a b c x i j) ∧
    2*emStress g F x 0 1= -P := by
  intro g F P
  have I : (g x)⁻¹=gncInvMat 0 0 0 (a x) (b x) (c x) := by
    have R : g x=gncMetricMat 0 0 0 (a x) (b x) (c x) := by
      simp only [g,actualNHTailMetric,gncWrittenMetric,r,zero_mul]
    rw [R,gnc_true_matrix_inverse _ _ _ _ _ _ d.ne']
  have Fc : F x=!![0,-ψ x,0,0;ψ x,0,0,0;0,0,0,ζ x;0,0,-ζ x,0] := by
    simp only [F,actualNHTailMaxwellForm,r,zero_mul,neg_zero]
  have Gc : g x=gncMetricMat 0 0 0 (a x) (b x) (c x) := by
    simp only [g,actualNHTailMetric,gncWrittenMetric,r,zero_mul]
  have Pc : P=(ψ x)^2+(ζ x)^2/gncScreenDet (a x) (b x) (c x) := by
    unfold P actualNHScreenElectromagneticPotential
    rw [actualNH_same_screen_magnetic_square_reads_density a b c ζ x d.le]
  constructor
  · intro i j
    unfold emStress raiseTwo
    rw [I,Fc,Gc,Pc]
    fin_cases i <;> fin_cases j <;>
      simp [gncInvMat,gncMetricMat,Fin.sum_univ_four,actualNHScreenCov,actualNHScreenIx] <;>
      field_simp [d.ne'] <;> unfold gncScreenDet <;> ring
  · unfold emStress raiseTwo
    rw [I,Fc,Gc,Pc]
    simp [gncInvMat,gncMetricMat,Fin.sum_univ_four]
    field_simp [d.ne']
    unfold gncScreenDet
    ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_screen_magnetic_square_reads_density
#print axioms EMClassification.Tod4.actualNH_same_physical_Maxwell_sheet_stress
