import TOD6_HORIZON_ACTUAL_RECOVERED_INTERIOR_ARC_VELOCITY_TIP
import TOD6_HORIZON_ACTUAL_AFFINE_VELOCITY_UNIT_PHYSICAL_PHASE

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Original cut log tip data are transported to the same interior
true arc and its genuine auxiliary-unit physical phase. This uses
positivity of the recovered affine ratio for the physical direction. -/
theorem ClassificationInput.actual_recovered_tip_gives_same_original_unit_phase
    (H : ClassificationInput (M:=M) (S:=S)) (O₀ : (x : M) → TVec x)
    (K : Set M) (p : M) {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    {A : ActualChartIVP (coordTensor H.g p) O z} (B : ActualNormalBox A)
    (hG : RegularSpray (coordTensor H.g p) O)
    {x y : SpaceTimeModel} (hx : x ∈ ball z B.r) (hy : y ∈ ball z B.r)
    (hyT : y ∈ (extChartAt STModel p).target) (hK : (extChartAt STModel p).symm y ∈ K)
    (v : SpaceTimeModel) (r : ℝ) (hr : 0 < r) (hri : r/2 ∈ Icc (-1:ℝ) 1)
    (hv : ‖(2:ℝ) • v‖ < B.δ) (hLog : B.log x y = r • v)
    (hNull : chartB (coordTensor H.g p) y (B.tip x y) (B.tip x y) = 0)
    (hTime : chartB (coordTensor H.g p) y (B.tip x y) (writtenTime H.timeDirection p y) ≤ 0)
    (hAux : 0 < H.originalAuxiliaryNullMetric O₀ p y (B.tip x y) (B.tip x y)) :
    let w := (A.unitArc (x,(2:ℝ) • v) (r/2)).2
    let a := Real.sqrt (H.originalAuxiliaryNullMetric O₀ p y w w)
    let phase : OriginalHorizonPhase M := ⟨phaseOut p (y,a⁻¹ • w)⟩
    phase ∈ H.originalAuxUnitNullPhysicalPhase O₀ K := by
  dsimp only
  let w := (A.unitArc (x,(2:ℝ) • v) (r/2)).2
  let s := r/2
  have hs : 0 < s := half_pos hr
  have hTip : B.tip x y = s • w :=
    B.actual_recovered_interior_arc_velocity_reads_same_log_tip hG hx hy v r hri hv hLog
  rw [hTip] at hNull hTime hAux
  simp only [map_smul,smul_apply,smul_eq_mul] at hNull hTime hAux
  have hN : chartB (coordTensor H.g p) y w w = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hNull).resolve_left hs.ne')).resolve_left hs.ne'
  have hT : chartB (coordTensor H.g p) y w (writtenTime H.timeDirection p y) ≤ 0 :=
    nonpos_of_mul_nonpos_right hTime hs
  have hP : 0 < H.originalAuxiliaryNullMetric O₀ p y w w := by
    by_contra! hf
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hs.le
      (mul_nonpos_of_nonneg_of_nonpos hs.le hf))) hAux
  exact H.actual_affine_null_velocity_enters_original_unit_phase O₀ K p y w hyT hK hP hN hT

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_recovered_tip_gives_same_original_unit_phase
