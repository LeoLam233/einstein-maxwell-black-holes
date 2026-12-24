import C30RTod5TheRealProductAngularRoomSuppliesItsOwnActualEuclideanKillingAreaChartWithTheSameFourMetricSlotsR4
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.Pi

namespace EMClassification.Tod4
open Function MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "Ω" => (ℝ×ℝ)

/-- The old dual-label display of the same two physical angular axes
does not introduce a coordinate area multiplier. The projection is
literally the standard product of the two real coordinates. -/
theorem c30rTod5_reading_the_same_two_original_angular_coordinates_preserves_euclidean_area_exactly :
    MeasurePreserving (c30rTod5ReadSameProductAngle:E₂→Ω) (volume:Measure E₂)
      ((volume:Measure ℝ).prod volume) := by
  let R:E₂→(Fin 2→ℝ):=WithLp.ofLp
  let W:(Fin 2→ℝ)→E₂:=WithLp.toLp 2
  have wm:MeasurePreserving W volume volume:=PiLp.volume_preserving_toLp (Fin 2)
  have rm:Measurable R:=by
    measurability
  have hRW:R∘W=id:=rfl
  have hr:MeasurePreserving R volume volume:=by
    refine ⟨rm,?_⟩
    calc
      _ = Measure.map R (Measure.map W (volume:Measure (Fin 2→ℝ))) :=
        congrArg (Measure.map R) wm.map_eq.symm
      _ = Measure.map (R∘W) (volume:Measure (Fin 2→ℝ)) :=
        Measure.map_map rm wm.measurable
      _ = _ := by rw [hRW,Measure.map_id]
  let E: (Fin 2→ℝ)≃ᵐΩ:=MeasurableEquiv.piFinTwo (fun _ : Fin 2=>ℝ)
  have hE:MeasurePreserving E volume ((volume:Measure ℝ).prod volume):=
    measurePreserving_piFinTwo (fun _ : Fin 2=>(volume:Measure ℝ))
  have eq:(fun z:E₂=>c30rTod5ReadSameProductAngle z)=E∘R:=by
    funext z
    rfl
  change MeasurePreserving (fun z:E₂=>c30rTod5ReadSameProductAngle z) _ _
  rw [eq]
  exact hE.comp hr

theorem c30rTod5_writing_the_same_two_original_angular_coordinates_preserves_the_real_product_area :
    MeasurePreserving (c30rTod5WriteSameProductAngle:Ω→E₂)
      ((volume:Measure ℝ).prod volume) (volume:Measure E₂) := by
  let R:=c30rTod5ReadSameProductAngle
  let W:=c30rTod5WriteSameProductAngle
  have wr:W∘R=id:=funext c30rTod5_write_read_same_product_angle
  have h:=c30rTod5_reading_the_same_two_original_angular_coordinates_preserves_euclidean_area_exactly
  refine ⟨W.continuous.measurable,?_⟩
  change Measure.map W ((volume:Measure ℝ).prod volume)=volume
  rw [←h.map_eq,Measure.map_map W.continuous.measurable R.continuous.measurable,wr,Measure.map_id]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_reading_the_same_two_original_angular_coordinates_preserves_euclidean_area_exactly
#print axioms EMClassification.Tod4.c30rTod5_writing_the_same_two_original_angular_coordinates_preserves_the_real_product_area