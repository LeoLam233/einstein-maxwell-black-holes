import NULL_AREA_RESTRICTED_LABEL_JET_R3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- The three nearby normals y+εe_i give independent plane equations,
provided that ε avoids the single exceptional nonzero-rank parameter. -/
theorem other_end_actual_nearby_normal_rows_are_independent
    (l : SpaceModel →L[ℝ] ℝ) (ε : ℝ) (hε : ε ≠ 0)
    (w : SpaceModel) (hw : ε+l w ≠ 0) :
    Injective (ε • ContinuousLinearMap.id ℝ SpaceModel + l.smulRight w) := by
  let L : SpaceModel →L[ℝ] SpaceModel := ε • ContinuousLinearMap.id ℝ SpaceModel + l.smulRight w
  have hKer (x : SpaceModel) (hx : L x = 0) : x = 0 := by
    have h0 : ε • x + l x • w = 0 := hx
    have h1 := congrArg l h0
    simp only [map_add,map_smul,smul_eq_mul,map_zero] at h1
    have hProd : (ε+l w)*l x = 0 := by linarith
    have hLzero : l x = 0 := (mul_eq_zero.mp hProd).resolve_left hw
    rw [hLzero,zero_smul,add_zero] at h0
    exact (smul_eq_zero.mp h0).resolve_left hε
  intro x y hxy
  exact sub_eq_zero.mp (hKer (x-y) (by rw [map_sub,hxy,sub_self]))

theorem other_end_actual_three_nearby_plane_axes_in_any_open_cap
    (U : Set SpaceModel) (hU : IsOpen U) (y : SpaceModel) (hy : y ∈ U) (c : ℝ) :
    ∃ ε > 0, ε+c ≠ 0 ∧ ∀ i : Fin 3, y + ε • endUnitAxis i ∈ U := by
  have hAll (i : Fin 3) : ∀ᶠ ε : ℝ in 𝓝 0, y + ε • endUnitAxis i ∈ U := by
    have hC : Continuous (fun ε : ℝ => y + ε • endUnitAxis i) := by fun_prop
    have ht : y + (0:ℝ) • endUnitAxis i ∈ U := by simpa using hy
    exact hC.continuousAt.eventually_mem (hU.mem_nhds ht)
  have he : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i : Fin 3, y + ε • endUnitAxis i ∈ U :=
    eventually_all.mpr hAll
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp he
  let ε := δ/2
  have hI (z : ℝ) (hz : 0 < z) (hZ : z < δ) :
      ∀ i : Fin 3, y + z • endUnitAxis i ∈ U :=
    hBall (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hz] using hZ)
  by_cases h : ε+c = 0
  · refine ⟨δ/3,by positivity,by linarith [show ε = δ/2 from rfl], hI _ (by positivity) (by linarith)⟩
  · exact ⟨ε,half_pos hδ,h,hI _ (half_pos hδ) (half_lt_self hδ)⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_nearby_normal_rows_are_independent
#print axioms EMClassification.other_end_actual_three_nearby_plane_axes_in_any_open_cap

