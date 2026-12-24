import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_NORMALIZED_COMPLEX_COMPACT_VALUE_ROOM_R5
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_ERNST_FIXED_COMPLEX_SMOOTH_CHAMBER

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.RestHarmonic
noncomputable section

def actualOuterTrueAnnularErnstInput
    (E Φ : SpaceModel→ℂ) (x y : SpaceModel) : ActualOuterErnstAnnularComplexData :=
  let r := ‖x‖
  let z := actualGraphOuterDilation x (r/4) y
  (((r:ℂ)*actualWeakErnstU E z,(r:ℂ)*Φ z),r⁻¹)

/-- C30R's same critical log expansion pays the entire reciprocal
chamber of the true far pressure. The radius is picked once and
works for every direction and all points of each fixed annulus. -/
theorem actualOuter_same_critical_Ernst_maps_own_real_pressure_chamber
    (E Φ : SpaceModel→ℂ) (β : ℂ) (R K : ℝ) (K0 : 0≤K)
    (W : ∀ x : SpaceModel,R<‖x‖→ restActualComplexCriticalFirstAt E Φ 2 β K x) :
    let B := 2*(‖β‖+1)
    ∃ S≥2,∀ x : SpaceModel,S<‖x‖→MapsTo (actualOuterTrueAnnularErnstInput E Φ x)
      (ball 0 2) (actualOuterErnstPhysicalParameterCompact B) := by
  intro B
  obtain ⟨S,S2,Sval⟩ := actualOuter_original_complex_Ernst_annular_values_stay_off_zero E Φ β R K K0 W
  let T := max S ((actualOuterErnstParameterEpsilon B)⁻¹)
  let d := actualOuterErnstParameterEpsilon B
  have D : 0<d := by unfold d actualOuterErnstParameterEpsilon; positivity
  refine ⟨T,S2.trans (le_max_left _ _),fun x X y Y=>?_⟩
  obtain ⟨Q,U,V,r0,_r1⟩ := Sval x y ((le_max_left _ _).trans_lt X) Y
  have rr : 0<‖x‖ := (by norm_num : (0:ℝ)<2).trans_le (S2.trans ((le_max_left _ _).trans X.le))
  have S : d⁻¹≤‖x‖ := (le_max_right S _).trans X.le
  have QQ : ‖x‖⁻¹≤d := by
    have e := (inv_le_inv₀ rr (inv_pos.mpr D)).mpr S
    rwa [inv_inv] at e
  exact ⟨⟨⟨by rwa [mem_closedBall,dist_zero_right],Q⟩,
      by rwa [mem_closedBall,dist_zero_right]⟩,r0,QQ⟩

/-- Reading back the smooth normalized pressure factors uses the
original Ernst fields at the very same physical sample. -/
theorem actualOuter_same_annular_composite_reads_true_Λ_and_σ
    (E Φ : SpaceModel→ℂ) (Λ m : SpaceModel→ℝ) (x y : SpaceModel)
    (X : x≠0)
    (U : actualWeakErnstU E (actualGraphOuterDilation x (‖x‖/4) y)≠0)
    (B : 0≤Λ (actualGraphOuterDilation x (‖x‖/4) y))
    (HH : let z := actualGraphOuterDilation x (‖x‖/4) y
      let P := actualWeakErnstP E z
      let C := actualWeakErnstC E Φ z
      Λ z^2=P.re^2+(-P.im)^2+C.re^2+C.im^2-1 ∧
        m z=P.re+1-(C.re^2+C.im^2)/2) :
    let z := actualGraphOuterDilation x (‖x‖/4) y
    actualOuterAnnularErnstPressureFactors (actualOuterAnnularErnstScalars (actualOuterTrueAnnularErnstInput E Φ x y))=
      (Λ z/‖x‖,Λ z/(2*m z)) := by
  let z := actualGraphOuterDilation x (‖x‖/4) y
  let P := actualWeakErnstP E z
  let C := actualWeakErnstC E Φ z
  have r0 := norm_pos_iff.mpr X
  change actualOuterAnnularErnstPressureFactors
    (actualOuterAnnularErnstScalars (((‖x‖:ℂ)*actualWeakErnstU E z,(‖x‖:ℂ)*Φ z),‖x‖⁻¹))=_
  rw [actualOuter_ernst_annular_complex_parameter_is_same_physical_reciprocal E Φ z ‖x‖ r0.ne' U]
  exact (actualOuter_actual_ernst_annular_pressure_factors_read_same ‖x‖ (Λ z) (m z) P.re (-P.im)
    C.re C.im r0 B HH.1 HH.2).2.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_critical_Ernst_maps_own_real_pressure_chamber
#print axioms EMClassification.Tod4.actualOuter_same_annular_composite_reads_true_Λ_and_σ
