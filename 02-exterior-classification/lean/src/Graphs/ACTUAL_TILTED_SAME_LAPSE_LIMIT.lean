import TOD4_GRAPH_ACTUAL_TILTED_SAME_PRESSURE_NORMAL_LIMIT_R2
import GEODESIC_ACTUAL_NORMAL_ENERGY

/-! The physical lapse of the convergent tilted graphs is
the same negative g(normal,T) contraction. This uses the
unmodified original T slots, even if the limit lapse is
zero or T has changed causal character. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_tilted_same_physical_lapse_pairing_limit
    (G : ℕ→Cov2) (G₀ : Cov2)
    (z : ℕ→SpaceTimeModel) (z₀ : SpaceTimeModel)
    (n T : ℕ→SpaceTimeModel) (n₀ T₀ : SpaceTimeModel)
    (g : ∀ a b,Tendsto (fun j=>G j (z j) a b) atTop (𝓝 (G₀ z₀ a b)))
    (normal : ∀ a,Tendsto (fun j=>n j a) atTop (𝓝 (n₀ a)))
    (killing : ∀ a,Tendsto (fun j=>T j a) atTop (𝓝 (T₀ a))) :
    Tendsto (fun j=>-chartB (G j) (z j) (n j) (T j)) atTop
      (𝓝 (-chartB G₀ z₀ n₀ T₀)) := by
  simp_rw [chartB_eval]
  exact (tendsto_finsetSum (Finset.univ : Finset Ix4) (fun a _=>
    tendsto_finsetSum (Finset.univ : Finset Ix4) (fun b _=>(g a b).mul ((normal a).mul (killing b))))).neg

theorem actualGraph_tilted_same_outer_height_lapse_limit_is_nonnegative
    (G : ℕ→Cov2) (G₀ : Cov2)
    (z : ℕ→SpaceTimeModel) (z₀ : SpaceTimeModel)
    (p : ℕ→GraphSlopeField) (p₀ : GraphSlopeField)
    (T : ℕ→SpaceTimeModel) (T₀ : SpaceTimeModel)
    (g : ∀ a b,Tendsto (fun j=>G j (z j) a b) atTop (𝓝 (G₀ z₀ a b)))
    (I : ∀ a b,Tendsto (fun n=>((G n (z n))⁻¹) a b) atTop (𝓝 (((G₀ z₀)⁻¹) a b)))
    (J : ∀ i,Tendsto (fun n=>p n (z n) i) atTop (𝓝 (p₀ z₀ i)))
    (C : ∀ a,Tendsto (fun j=>T j a) atTop (𝓝 (T₀ a)))
    (c : ℝ) (c₀ : 0<c) (H : ∀ᶠ n in atTop,c≤stationaryGraphPressure (G n) (p n) (z n))
    (positive : ∀ᶠ j in atTop,0≤ -chartB (G j) (z j) (stationaryGraphNormalCoord (G j) (p j) (z j)) (T j)) :
    let n₀ := stationaryGraphNormalCoord G₀ p₀ z₀
    0≤ -chartB G₀ z₀ n₀ T₀ ∧
    Tendsto (fun j=>-chartB (G j) (z j) (stationaryGraphNormalCoord (G j) (p j) (z j)) (T j))
      atTop (𝓝 (-chartB G₀ z₀ n₀ T₀)) := by
  intro n₀
  obtain ⟨_,_,R⟩ := actualGraph_same_tilted_inverse_and_slope_preserve_pressure_and_normal
    G G₀ p p₀ z z₀ I J c c₀ H
  have N := actualGraph_tilted_same_physical_lapse_pairing_limit G G₀ z z₀
    (fun j=>stationaryGraphNormalCoord (G j) (p j) (z j)) T n₀ T₀ g R C
  exact ⟨ge_of_tendsto N positive,N⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_tilted_same_physical_lapse_pairing_limit
#print axioms EMClassification.Tod4.actualGraph_tilted_same_outer_height_lapse_limit_is_nonnegative
