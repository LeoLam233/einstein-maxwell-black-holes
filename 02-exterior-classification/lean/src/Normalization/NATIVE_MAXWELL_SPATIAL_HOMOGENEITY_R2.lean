import TOD2_NORM_REAL_TAIL_MAXWELL_NATIVE_CUT_COST_R2

/-! Actual source estimate on every spatial vector, with
the true norm of that vector explicit for graph pullback. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped Manifold Topology ContDiff
noncomputable section
set_option maxRecDepth 4350
set_option maxHeartbeats 1950000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

theorem norm_spatial_real_contractions_from_unit_ball
    (a : E→L[ℝ]ℝ) (K : ℝ)
    (price : ∀u:E,‖u‖≤1→|a u|≤K) (u : E) :
    |a u|≤K*‖u‖ := by
  by_cases z:u=0
  · simp [z]
  have n0 : 0<‖u‖ := norm_pos_iff.mpr z
  let w := ‖u‖⁻¹ • u
  have w1 : ‖w‖=1 := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr n0),inv_mul_cancel₀ n0.ne']
  have wU : u= ‖u‖ • w := by
    unfold w
    rw [smul_smul,mul_inv_cancel₀ n0.ne',one_smul]
  calc
    _=|a (‖u‖ • w)| := congrArg (fun v:E=>|a v|) wU
    _= |a w| * ‖u‖ := by rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos n0,mul_comm]
    _≤K*‖u‖ := mul_le_mul_of_nonneg_right (price w w1.le) n0.le

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_native_Maxwell_original_cut_any_spatial_vector
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃R≥H.R,∃C>0,∀x:E,R<‖x‖→∀u:E,
      let z := normOriginalTailFrame (0,x)
      let p := normOriginalTailFrame (0,u)
      |H.normRealTailElectricContraction z p|≤C*‖x‖^(-1-H.selectedEnd.exponent/2:ℝ)*‖u‖ ∧
      |H.normRealTailMagneticContraction z p|≤C*‖x‖^(-1-H.selectedEnd.exponent/2:ℝ)*‖u‖ := by
  obtain ⟨R,r,C,c0,W⟩ := H.norm_real_native_Maxwell_on_original_cut_decay
  refine ⟨R,r,C,c0,fun x hx u=>?_⟩
  let L := normOriginalTailFrame.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ E)
  let z := normOriginalTailFrame (0,x)
  let e := (H.normRealTailElectricContraction z).comp L
  let m := (H.normRealTailMagneticContraction z).comp L
  exact ⟨norm_spatial_real_contractions_from_unit_ball e _ (fun v hv=>(W x hx v hv).1) u,
    norm_spatial_real_contractions_from_unit_ball m _ (fun v hv=>(W x hx v hv).2) u⟩

end
end EMClassification
#print axioms EMClassification.norm_spatial_real_contractions_from_unit_ball
#print axioms EMClassification.ClassificationInput.norm_native_Maxwell_original_cut_any_spatial_vector
