import TOD4_GRAPH_ACTUAL_VERTICAL_APPENDIX_FULL_JET_R4

/-! Strong continuity of the same physical graph pressure
and future unit normal in the true tilted chart. The uniform
margin remains strict in the limit, without a stationary
time transversality assumption. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_same_tilted_inverse_and_slope_preserve_pressure_and_normal
    (G : ℕ→Cov2) (G₀ : Cov2) (p : ℕ→GraphSlopeField) (p₀ : GraphSlopeField)
    (z : ℕ→SpaceTimeModel) (z₀ : SpaceTimeModel)
    (I : ∀ a b,Tendsto (fun n=>((G n (z n))⁻¹) a b) atTop (𝓝 (((G₀ z₀)⁻¹) a b)))
    (J : ∀ i,Tendsto (fun n=>p n (z n) i) atTop (𝓝 (p₀ z₀ i)))
    (c : ℝ) (c₀ : 0<c) (H : ∀ᶠ n in atTop,c≤stationaryGraphPressure (G n) (p n) (z n)) :
    c≤stationaryGraphPressure G₀ p₀ z₀ ∧
    Tendsto (fun n=>stationaryGraphPressure (G n) (p n) (z n)) atTop
      (𝓝 (stationaryGraphPressure G₀ p₀ z₀)) ∧
    ∀ a : Ix4,Tendsto (fun n=>stationaryGraphNormalCoord (G n) (p n) (z n) a) atTop
      (𝓝 (stationaryGraphNormalCoord G₀ p₀ z₀ a)) := by
  have P : Tendsto (fun n=>stationaryGraphPressure (G n) (p n) (z n)) atTop
      (𝓝 (stationaryGraphPressure G₀ p₀ z₀)) := by
    unfold stationaryGraphPressure
    have s := tendsto_finsetSum (Finset.univ : Finset Ix3)
      (fun i _=>(I 0 i.succ).mul (J i))
    have d := tendsto_finsetSum (Finset.univ : Finset Ix3) (fun i _=>
      tendsto_finsetSum (Finset.univ : Finset Ix3) (fun j _=>((I i.succ j.succ).mul (J i)).mul (J j)))
    exact (((tendsto_const_nhds (x:=(0:ℝ))).sub (I 0 0)).add
      ((tendsto_const_nhds (x:=(2:ℝ))).mul s)).sub d
  have L : c≤stationaryGraphPressure G₀ p₀ z₀ := ge_of_tendsto P H
  refine ⟨L,P,?_⟩
  intro a
  change Tendsto (fun n=>((∑ j : Ix3,((G n (z n))⁻¹) a j.succ*p n (z n) j)-
    ((G n (z n))⁻¹) a 0)/Real.sqrt (stationaryGraphPressure (G n) (p n) (z n))) atTop
      (𝓝 (((∑ j : Ix3,((G₀ z₀)⁻¹) a j.succ*p₀ z₀ j)-((G₀ z₀)⁻¹) a 0)/
        Real.sqrt (stationaryGraphPressure G₀ p₀ z₀)))
  have E := tendsto_finsetSum (Finset.univ : Finset Ix3) (fun j _=>(I a j.succ).mul (J j))
  have S := (Real.continuous_sqrt.continuousAt.tendsto).comp P
  exact (E.sub (I a 0)).div S (Real.sqrt_pos.mpr (c₀.trans_le L)).ne'

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_tilted_inverse_and_slope_preserve_pressure_and_normal
