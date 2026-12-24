import TOD4_DEGENERATE_END_ACTUAL_NH_SHEET_FULL_CONNECTION_TABLE

/-! Raise the *same* limiting real Maxwell form in the *same*
native GNC inverse. The signed h contribution from the
magnetic screen row is retained through the real radial factor. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHTailMaxwellForm (ψ ζ : SpaceTimeModel→ℝ) : Cov2 :=
  fun x=>
    let r := axisRead 1 x
    let p := r*chartPartial ψ x 2
    let q := r*chartPartial ψ x 3
    !![0,-ψ x,-p,-q;ψ x,0,0,0;p,0,0,ζ x;q,0,-ζ x,0]

def actualNHScreenMagnetic (ζ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![0,ζ x;-ζ x,0]

def actualNHTailRaisedMaxwell (g F : Cov2) (x : SpaceTimeModel) (p q : Ix4) : ℝ :=
  ∑ i : Ix4,∑ j : Ix4,((g x)⁻¹) p i*((g x)⁻¹) q j*F x i j

theorem actualNH_same_real_Maxwell_raised_radial_slot
    (ellV h₁ h₂ a b c ψ ζ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : gncScreenDet (a x) (b x) (c x)≠0) (i : Fin 2) :
    actualNHTailRaisedMaxwell (actualNHTailMetric ellV h₁ h₂ a b c) (actualNHTailMaxwellForm ψ ζ)
      x 1 (actualNHScreenIx i)=axisRead 1 x*
        (ψ x*actualNHScreenRaisedH h₁ h₂ a b c x i-
        (∑ j : Fin 2,actualNHScreenInverse a b c x i j*chartPartial ψ x (actualNHScreenIx j))-
        ∑ j : Fin 2,∑ k : Fin 2,actualNHScreenRaisedH h₁ h₂ a b c x j*
          actualNHScreenInverse a b c x i k*actualNHScreenMagnetic ζ x j k) := by
  let g := actualNHTailMetric ellV h₁ h₂ a b c
  have I : (g x)⁻¹=gncInvMat (axisRead 1 x*(axisRead 1 x*ellV x))
      (axisRead 1 x*h₁ x) (axisRead 1 x*h₂ x) (a x) (b x) (c x) :=
    gnc_true_matrix_inverse _ _ _ _ _ _ d
  unfold actualNHTailRaisedMaxwell
  change (∑ p : Ix4,∑ q : Ix4,((g x)⁻¹) 1 p*((g x)⁻¹) (actualNHScreenIx i) q*
    actualNHTailMaxwellForm ψ ζ x p q)=_
  rw [I]
  fin_cases i <;>
    simp [actualNHScreenIx,gncInvMat,actualNHTailMaxwellForm,actualNHScreenRaisedH,
      actualNHScreenInverse,actualNHScreenMagnetic,Fin.sum_univ_four,Fin.sum_univ_two,div_eq_mul_inv] <;> ring

theorem actualNH_same_real_Maxwell_raised_screen_block
    (ellV h₁ h₂ a b c ψ ζ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : gncScreenDet (a x) (b x) (c x)≠0) (i j : Fin 2) :
    actualNHTailRaisedMaxwell (actualNHTailMetric ellV h₁ h₂ a b c) (actualNHTailMaxwellForm ψ ζ)
      x (actualNHScreenIx i) (actualNHScreenIx j)=
      ∑ k : Fin 2,∑ l : Fin 2,actualNHScreenInverse a b c x i k*
        actualNHScreenInverse a b c x j l*actualNHScreenMagnetic ζ x k l := by
  let g := actualNHTailMetric ellV h₁ h₂ a b c
  have I : (g x)⁻¹=gncInvMat (axisRead 1 x*(axisRead 1 x*ellV x))
      (axisRead 1 x*h₁ x) (axisRead 1 x*h₂ x) (a x) (b x) (c x) :=
    gnc_true_matrix_inverse _ _ _ _ _ _ d
  unfold actualNHTailRaisedMaxwell
  change (∑ p : Ix4,∑ q : Ix4,((g x)⁻¹) (actualNHScreenIx i) p*((g x)⁻¹) (actualNHScreenIx j) q*
    actualNHTailMaxwellForm ψ ζ x p q)=_
  rw [I]
  fin_cases i <;> fin_cases j <;>
    simp [actualNHScreenIx,gncInvMat,actualNHTailMaxwellForm,actualNHScreenInverse,
      actualNHScreenMagnetic,Fin.sum_univ_four,Fin.sum_univ_two,div_eq_mul_inv]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_real_Maxwell_raised_radial_slot
#print axioms EMClassification.Tod4.actualNH_same_real_Maxwell_raised_screen_block