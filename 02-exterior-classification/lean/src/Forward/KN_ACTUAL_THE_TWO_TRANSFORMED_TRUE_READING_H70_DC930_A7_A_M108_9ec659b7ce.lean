import TOD2_FORWARD_KN_ACTUAL_ONE_REAL_ORIGINAL_ERNST_SOURCE_PAYS_THE_SAME_PAIRED_DIRAC_ELECTRIC_FIELD_ITS_CLOSED_CURVATURE_AND_THEIR_TWO_NATIVE_DIVE_H59F45D1140_M105
namespace EMClassification.Tod3.Recovery
open Set Tod4 RestHarmonic StationaryRotation StationaryTransform SpinClifford SpinEnd PairedGeometry SwitchedFlux ChartCovariance
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_any_two_genuine_vertical_primitives_which_agree_at_one_original_event_give_the_same_values_of_both_transformed_complex_fields_and_all_four_real_normal_Maxwell_readings_in_the_identical_physical_tetrad
    (g:Cov2) (U Φ:E→ℂ) (F H:E→Two) (w v:ℝ→E→V4) (t:ℝ) (x:E) (J:FourMatrix) (sgn:ℝ)
    (same:w t x=v t x):
    let G:=fun b=>registeredAngleMetric g U b t
    let A:=fun b=>registeredAngleFirst U Φ F H b t
    let B:=fun b=>registeredAngleSecond U H b t
    G w x=G v x ∧ A w x=A v x ∧ B w x=B v x ∧
      actualPairElectricWritten (readRealTwo (A w)) x J=actualPairElectricWritten (readRealTwo (A v)) x J ∧
      actualPairMagneticWritten (G w) (readRealTwo (A w)) x J sgn=actualPairMagneticWritten (G v) (readRealTwo (A v)) x J sgn ∧
      actualPairElectricWritten (readRealTwo (B w)) x J=actualPairElectricWritten (readRealTwo (B v)) x J ∧
      actualPairMagneticWritten (G w) (readRealTwo (B w)) x J sgn=actualPairMagneticWritten (G v) (readRealTwo (B v)) x J sgn:=by
  intro G A B
  have m:G w x=G v x:=by simp only [G,registeredAngleMetric,transformedPhysicalMetric,same]
  have a:A w x=A v x:=by simp only [A,registeredAngleFirst,rankScaledField,rankUnscaledField,same]
  have b:B w x=B v x:=by simp only [B,registeredAngleSecond,rankScaledField,rankUnscaledField,same]
  have ar:readRealTwo (A w) x=readRealTwo (A v) x:=by funext i j;exact congrArg (fun M:Two=>(M i j).re) a
  have br:readRealTwo (B w) x=readRealTwo (B v) x:=by funext i j;exact congrArg (fun M:Two=>(M i j).re) b
  exact ⟨m,a,b,by simp only [actualPairElectricWritten,ar],by simp only [actualPairMagneticWritten,ar,m],
    by simp only [actualPairElectricWritten,br],by simp only [actualPairMagneticWritten,br,m]⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_any_two_genuine_vertical_primitives_which_agree_at_one_original_event_give_the_same_values_of_both_transformed_complex_fields_and_all_four_real_normal_Maxwell_readings_in_the_identical_physical_tetrad
