import TOD2_CORNER_GNC_ACTUAL_COMPLETED_QUADRANT_BOOST_PERIOD_R10

/-! The complex field is completed component by component with the
same original period. Its physical real part is therefore the same
Faraday, not another Maxwell field. -/
namespace EMClassification.WedgeEdge
open Set Filter
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

local notation "A" => (Fin 2→ℝ)
local notation "Y" => (GNCVector (Fin 2→ℝ))

def gncActualCompletedComplexCoefficient (κ P:ℝ) (f:SpaceTimeModel→ℂ) (z:SpaceTimeModel) : ℂ :=
  (gncActualCompletedCornerCoefficient κ P (fun y=>(f y).re) z:ℂ)+
    Complex.I*(gncActualCompletedCornerCoefficient κ P (fun y=>(f y).im) z:ℂ)

def gncActualCompletedFaradayValue
    (κ P:ℝ) (e:SpaceTimeModel→ℂ) (J X:Fin 2→SpaceTimeModel→ℂ)
    (B:Fin 2→Fin 2→SpaceTimeModel→ℂ) (z:SpaceTimeModel) (u w:Y) : ℂ :=
  gncQuadrantFaradayValue κ (axisRead 0 z) (axisRead 1 z) (gncActualCompletedComplexCoefficient κ P e z)
    (fun v:A=>∑i:Fin 2,gncActualCompletedComplexCoefficient κ P (J i) z*(v i:ℂ))
    (fun v:A=>∑i:Fin 2,gncActualCompletedComplexCoefficient κ P (X i) z*(v i:ℂ))
    (fun v w:A=>∑i:Fin 2,∑j:Fin 2,gncActualCompletedComplexCoefficient κ P (B i j) z*(v i:ℂ)*(w j:ℂ))
    u w

theorem gnc_actual_completed_real_coefficient_is_literal_in_positive_quadrant
    (κ P:ℝ) (f:SpaceTimeModel→ℝ) (z:SpaceTimeModel)
    (A0:0<z 0) (B0:0<z 1) :
    gncActualCompletedCornerCoefficient κ P f z=f (gncActualLogQuadrant κ z) := by
  unfold gncActualCompletedCornerCoefficient gncActualZeroOutsideOpenQuadrant
  rw [ite_eq_left ⟨A0,B0⟩,←gnc_actual_mean_erases_the_exact_log_pole κ z]
  simp only [Function.comp_apply]
  change gncActualMeanOnOriginalTimeZero P f (gncActualLogQuadrant κ z)+
    (f (gncActualLogQuadrant κ z)-gncActualMeanOnOriginalTimeZero P f (gncActualLogQuadrant κ z))=_
  ring

theorem gnc_actual_completed_complex_coefficient_is_literal_in_positive_quadrant
    (κ P:ℝ) (f:SpaceTimeModel→ℂ) (z:SpaceTimeModel)
    (A0:0<z 0) (B0:0<z 1) :
    gncActualCompletedComplexCoefficient κ P f z=f (gncActualLogQuadrant κ z) := by
  unfold gncActualCompletedComplexCoefficient
  rw [gnc_actual_completed_real_coefficient_is_literal_in_positive_quadrant κ P _ z A0 B0,
    gnc_actual_completed_real_coefficient_is_literal_in_positive_quadrant κ P _ z A0 B0]
  apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

theorem gnc_actual_completed_complex_coefficient_retains_original_positive_boost
    (κ P:ℝ) (κ0:κ≠0) (O:Set SpaceTimeModel) (f:SpaceTimeModel→ℂ)
    (Per:∀x∈O,f (x+P • eAxis 0)=f x) (z:SpaceTimeModel)
    (room:0<z 0→0<z 1→gncActualLogQuadrant κ z∈O) :
    gncActualCompletedComplexCoefficient κ P f (gncActualFourQuadrantBoost (Real.exp (κ*P)) z)=
      gncActualCompletedComplexCoefficient κ P f z := by
  unfold gncActualCompletedComplexCoefficient
  rw [gnc_actual_completed_periodic_coefficient_same_positive_boost κ P κ0 O _ 
      (fun x X=>congrArg Complex.re (Per x X)) z room,
    gnc_actual_completed_periodic_coefficient_same_positive_boost κ P κ0 O _
      (fun x X=>congrArg Complex.im (Per x X)) z room]

theorem gnc_actual_completed_Faraday_exact_original_on_open_quadrant
    (κ P:ℝ) (κ0:κ≠0) (e:SpaceTimeModel→ℂ) (J X:Fin 2→SpaceTimeModel→ℂ)
    (B:Fin 2→Fin 2→SpaceTimeModel→ℂ) (z:SpaceTimeModel) (u w:Y)
    (A0:0<z 0) (B0:0<z 1) :
    let x:=gncActualLogQuadrant κ z
    let r:=κ*z 0*z 1/2
    gncActualCompletedFaradayValue κ P e J X B z u w =
      gncActualFaradayValue (e x) (fun v:A=>∑i:Fin 2,J i x*(v i:ℂ))
        (fun v:A=>((r:ℝ):ℂ)*(∑i:Fin 2,X i x*(v i:ℂ)))
        (fun v w:A=>∑i:Fin 2,∑j:Fin 2,B i j x*(v i:ℂ)*(w j:ℂ))
        (quadrantToGNCVector κ (z 0) (z 1) u) (quadrantToGNCVector κ (z 0) (z 1) w) := by
  intro x r
  unfold gncActualCompletedFaradayValue
  simp only [gnc_actual_completed_complex_coefficient_is_literal_in_positive_quadrant κ P _ z A0 B0]
  exact (gnc_actual_quadrant_Faraday_pull_exact κ (z 0) (z 1) κ0 A0.ne' (e x) _ _ _ _
    (fun _=>rfl) u w).symm

theorem gnc_actual_completed_Faraday_genuine_local_period_isometry
    (κ P:ℝ) (κ0:κ≠0) (e:SpaceTimeModel→ℂ) (J X:Fin 2→SpaceTimeModel→ℂ)
    (B:Fin 2→Fin 2→SpaceTimeModel→ℂ) (O:Set SpaceTimeModel)
    (E:∀x∈O,e (x+P • eAxis 0)=e x)
    (Jp:∀i,∀x∈O,J i (x+P • eAxis 0)=J i x) (Xp:∀i,∀x∈O,X i (x+P • eAxis 0)=X i x)
    (Bp:∀i j,∀x∈O,B i j (x+P • eAxis 0)=B i j x)
    (z:SpaceTimeModel) (u w:Y) (Room:0<z 0→0<z 1→gncActualLogQuadrant κ z∈O) :
    let a:=Real.exp (κ*P)
    gncActualCompletedFaradayValue κ P e J X B (gncActualFourQuadrantBoost a z)
      (gncQuadrantBoostVelocity a u) (gncQuadrantBoostVelocity a w)=
        gncActualCompletedFaradayValue κ P e J X B z u w := by
  intro a
  have a0 : a≠0 := (Real.exp_pos _).ne'
  have inv (f:SpaceTimeModel→ℂ) (per:∀x∈O,f (x+P • eAxis 0)=f x) :
      gncActualCompletedComplexCoefficient κ P f (gncActualFourQuadrantBoost a z)=
        gncActualCompletedComplexCoefficient κ P f z :=
    gnc_actual_completed_complex_coefficient_retains_original_positive_boost κ P κ0 O f per z Room
  have Ji (i:Fin 2) := inv _ (Jp i)
  have Xi (i:Fin 2) := inv _ (Xp i)
  have Bi (i j:Fin 2) := inv _ (Bp i j)
  unfold gncActualCompletedFaradayValue
  have H := gnc_actual_four_quadrant_boost_reads_all_coordinates a z
  rw [H.1,H.2.1,inv e E]
  simp only [Ji,Xi,Bi]
  exact gnc_artificial_original_boost_preserves_pulled_Faraday a κ _ _ a0 _ _ _ _ u w

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_complex_coefficient_is_literal_in_positive_quadrant
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_complex_coefficient_retains_original_positive_boost
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_Faraday_exact_original_on_open_quadrant
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_Faraday_genuine_local_period_isometry

