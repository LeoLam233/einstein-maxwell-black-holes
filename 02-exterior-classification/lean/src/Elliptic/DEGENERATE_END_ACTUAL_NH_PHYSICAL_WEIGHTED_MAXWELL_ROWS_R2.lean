import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_SHEET_MAXWELL_STRESS_R2
import TOD2_CORNER_GNC_ACTUAL_ADAPTED_NULL_SCREEN_FRAME
import integration_tod3.StationaryActualMaxwellNoCurrent

/-! The physical volume and the radial and screen rows of the
same raised Maxwell tensor in stationary near-horizon GNC. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHScreenAlternation : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;-1,0]

theorem actualNH_four_volume_reads_actual_screen_density
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : 0≤gncScreenDet (a x) (b x) (c x)) :
    chartVolumeDensity (actualNHTailMetric ellV h₁ h₂ a b c) x=actualNHScreenDensity a b c x := by
  unfold chartVolumeDensity actualNHScreenDensity actualNHTailMetric gncWrittenMetric
  rw [gnc_actual_written_null_screen_metric_det,abs_neg,abs_of_nonneg d]

theorem actualNH_true_raised_Maxwell_time_screen_zero
    (ellV h₁ h₂ a b c ψ ζ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : gncScreenDet (a x) (b x) (c x)≠0) (i : Fin 2) :
    actualNHTailRaisedMaxwell (actualNHTailMetric ellV h₁ h₂ a b c) (actualNHTailMaxwellForm ψ ζ)
      x 0 (actualNHScreenIx i)=0 := by
  let g := actualNHTailMetric ellV h₁ h₂ a b c
  have I : (g x)⁻¹=gncInvMat (axisRead 1 x*(axisRead 1 x*ellV x))
      (axisRead 1 x*h₁ x) (axisRead 1 x*h₂ x) (a x) (b x) (c x) :=
    gnc_true_matrix_inverse _ _ _ _ _ _ d
  unfold actualNHTailRaisedMaxwell
  change (∑ p : Ix4,∑ q : Ix4,((g x)⁻¹) 0 p*((g x)⁻¹) (actualNHScreenIx i) q*
    actualNHTailMaxwellForm ψ ζ x p q)=_
  rw [I]
  fin_cases i <;> simp [actualNHScreenIx,gncInvMat,actualNHTailMaxwellForm,Fin.sum_univ_four]

theorem actualNH_same_true_weighted_Maxwell_screen_rows
    (ellV h₁ h₂ a b c ψ ζ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : 0<gncScreenDet (a x) (b x) (c x)) (i j : Fin 2) :
    let g := actualNHTailMetric ellV h₁ h₂ a b c
    chartVolumeDensity g x*actualNHTailRaisedMaxwell g (actualNHTailMaxwellForm ψ ζ)
      x (actualNHScreenIx i) (actualNHScreenIx j)=
      actualNHScreenAlternation i j*actualNHScreenPhysicalMagnetism a b c ζ x := by
  intro g
  have H := actualNH_same_real_Maxwell_raised_screen_block ellV h₁ h₂ a b c ψ ζ x d.ne' i j
  rw [H,actualNH_four_volume_reads_actual_screen_density ellV h₁ h₂ a b c x d.le]
  let ρ := actualNHScreenDensity a b c x
  have ρsq : ρ^2=gncScreenDet (a x) (b x) (c x) := Real.sq_sqrt d.le
  have ρ₀ : ρ≠0 := (Real.sqrt_pos.mpr d).ne'
  have eq (a₀ b₀ : Fin 2) :
      (∑ k : Fin 2,∑ l : Fin 2,actualNHScreenInverse a b c x a₀ k*
        actualNHScreenInverse a b c x b₀ l*actualNHScreenMagnetic ζ x k l)=
      actualNHScreenAlternation a₀ b₀*ζ x/gncScreenDet (a x) (b x) (c x) := by
    fin_cases a₀ <;> fin_cases b₀ <;>
      simp [actualNHScreenInverse,actualNHScreenMagnetic,actualNHScreenAlternation,Fin.sum_univ_two] <;>
      field_simp [d.ne'] <;> unfold gncScreenDet <;> ring
  rw [eq i j]
  change ρ*(actualNHScreenAlternation i j*ζ x/gncScreenDet (a x) (b x) (c x))=
    actualNHScreenAlternation i j*(ζ x/ρ)
  rw [←ρsq]
  field_simp [ρ₀]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_four_volume_reads_actual_screen_density
#print axioms EMClassification.Tod4.actualNH_true_raised_Maxwell_time_screen_zero
#print axioms EMClassification.Tod4.actualNH_same_true_weighted_Maxwell_screen_rows
