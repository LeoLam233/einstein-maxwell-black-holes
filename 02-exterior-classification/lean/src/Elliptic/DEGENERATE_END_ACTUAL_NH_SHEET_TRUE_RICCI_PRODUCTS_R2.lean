import TOD4_DEGENERATE_END_ACTUAL_NH_SHEET_FULL_CONNECTION_TABLE

/-! The actual on-sheet quadratic Ricci terms, prior to
combining them with the exact derivatives of the same
thin GNC field. The two vr mixed products cancel, while
the two screen mixed terms add to -h_A h_B/2. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHConnectionRicciProducts
    (C : Ix4→Matrix Ix4 Ix4 ℝ) (i j : Ix4) : ℝ :=
  ∑ k : Ix4,∑ l : Ix4,(C k k l*C l i j-C k j l*C l i k)

def actualNHScreenRicciProducts
    (a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i j : Fin 2) : ℝ :=
  let C := actualNHScreenChristoffel a b c x
  ∑ k : Fin 2,∑ l : Fin 2,(C k k l*C l i j-C k j l*C l i k)

theorem actualNH_screen_Ricci_products_same_angular_table
    (h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i j : Fin 2) :
    actualNHConnectionRicciProducts (actualNHHorizonConnectionTable h₁ h₂ a b c x)
      (actualNHScreenIx i) (actualNHScreenIx j)=
      actualNHScreenRicciProducts a b c x i j-
        actualNHScreenOneForm h₁ h₂ i x*actualNHScreenOneForm h₁ h₂ j x/2 := by
  fin_cases i <;> fin_cases j <;>
    simp [actualNHConnectionRicciProducts,actualNHHorizonConnectionTable,actualNHScreenRicciProducts,
      actualNHScreenIx,actualNHScreenOneForm,Fin.sum_univ_four,Fin.sum_univ_two] <;> ring

theorem actualNH_radial_time_Ricci_products_same_angular_table
    (h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) :
    actualNHConnectionRicciProducts (actualNHHorizonConnectionTable h₁ h₂ a b c x) 0 1=
      (∑ k : Fin 2,∑ l : Fin 2,actualNHScreenChristoffel a b c x k k l*
        actualNHScreenRaisedH h₁ h₂ a b c x l)/2 := by
  simp [actualNHConnectionRicciProducts,actualNHHorizonConnectionTable,Fin.sum_univ_four,Fin.sum_univ_two]
  ring

theorem actualNH_true_horizon_screen_and_radial_time_Ricci_products
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (r : axisRead 1 x=0) (d : gncScreenDet (a x) (b x) (c x)≠0)
    (D₀ : DifferentiableAt ℝ ellV x) (D₁ : DifferentiableAt ℝ h₁ x) (D₂ : DifferentiableAt ℝ h₂ x)
    (aT : chartPartial a x 0=0) (bT : chartPartial b x 0=0) (cT : chartPartial c x 0=0)
    (aR : chartPartial a x 1=0) (bR : chartPartial b x 1=0) (cR : chartPartial c x 1=0) :
    let g := actualNHTailMetric ellV h₁ h₂ a b c
    let C := fun k i j=>christoffel g x k i j
    (∀ i j,actualNHConnectionRicciProducts C (actualNHScreenIx i) (actualNHScreenIx j)=
      actualNHScreenRicciProducts a b c x i j-
        actualNHScreenOneForm h₁ h₂ i x*actualNHScreenOneForm h₁ h₂ j x/2) ∧
    actualNHConnectionRicciProducts C 0 1=
      (∑ k : Fin 2,∑ l : Fin 2,actualNHScreenChristoffel a b c x k k l*
        actualNHScreenRaisedH h₁ h₂ a b c x l)/2 := by
  intro g C
  have Z : C=actualNHHorizonConnectionTable h₁ h₂ a b c x := by
    funext k i j
    exact actualNH_true_horizon_connection_table ellV h₁ h₂ a b c x r d D₀ D₁ D₂ aT bT cT aR bR cR k i j
  rw [Z]
  exact ⟨actualNH_screen_Ricci_products_same_angular_table h₁ h₂ a b c x,
    actualNH_radial_time_Ricci_products_same_angular_table h₁ h₂ a b c x⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_screen_Ricci_products_same_angular_table
#print axioms EMClassification.Tod4.actualNH_radial_time_Ricci_products_same_angular_table
#print axioms EMClassification.Tod4.actualNH_true_horizon_screen_and_radial_time_Ricci_products