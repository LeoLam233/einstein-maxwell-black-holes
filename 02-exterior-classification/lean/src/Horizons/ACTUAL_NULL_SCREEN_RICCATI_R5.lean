import TOD4_RAYCHAUDHURI_SAME_NORMAL_R4
import TOD6_HORIZON_NULL_SHAPE_SCREEN_SQUARE_R3
import TOD6_HORIZON_ZERO_RICCATI_TRACE_R4

open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section

set_option maxHeartbeats 500000 in
/-- The two screen slots of the actual covariant commutator, with
the same background connection and physical Ricci contraction. -/
theorem horizon_actual_null_screen_riccati
    (G : Cov2) (k : SpaceTimeModel → SpaceTimeModel) (x U V : SpaceTimeModel)
    (h : MetricConnectionAt G x) (hN : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)
    (hk : ContDiffAt ℝ (1+1) k x) (κ : ℝ) :
    let B := chartB G x
    let A := chartCovariantVectorSlot G k
    let acc := fun y => A y (k y)
    LightScreen B (k x) U V → B (k x) (k x) = 0 → B (k x) (eAxis 0) ≠ 0 →
    A x (k x) = κ • k x →
    (∀ a b, B (A x a) b = B (A x b) a) →
    (B U (chartCovariantVectorSlot G acc x U) +
      B V (chartCovariantVectorSlot G acc x V)) =
      κ*(B U (A x U)+B V (A x V)) →
    (B U (normChartNablaTwo G k x (k x) U)+B V (normChartNablaTwo G k x (k x) V)) = 0 →
    B U (A x U)+B V (A x V) = 0 →
    let r := (fun i => k x i) ⬝ᵥ (Matrix.of (ricci G x) *ᵥ fun j => k x j)
    0 ≤ r →
    (∀ a ∈ ({U,V} : Set SpaceTimeModel), ∀ b ∈ ({U,V} : Set SpaceTimeModel), B a (A x b) = 0) ∧
    r = 0 := by
  dsimp only
  intro hScreen hkk hkv hAk hSym hAcc hD hΘ hr
  let B := chartB G x
  let A := chartCovariantVectorSlot G k
  let acc := fun y => A y (k y)
  let e := ![U,V]
  let S : Matrix (Fin 2) (Fin 2) ℝ := fun i j => B (e i) (A x (e j))
  let r := (fun i => k x i) ⬝ᵥ (Matrix.of (ricci G x) *ᵥ fun j => k x j)
  have hA := chartCovariantVectorSlot_differentiable G k x h hN hk
  have hSlot (w : SpaceTimeModel) :
      B w (chartCovariantVectorSlot G acc x w) = B w (normChartNablaTwo G k x (k x) w) +
        B w (chartR G x w (k x) (k x)) + B w (A x (A x w)) := by
    have h₁ := actualNabla_acceleration_variable_slot G k x w (hk.differentiableAt (by norm_num)) hA
    have h₂ := norm_actual_ricci_commutator h hk w (k x)
    have hC : normChartCurvature G x w (k x) (k x) = chartR G x w (k x) (k x) := by
      unfold normChartCurvature chartR
      rw [h.torsion w (k x)]
      have hS :
          fderiv ℝ (chartGamma G) x (k x) w (k x) =
            fderiv ℝ (chartGamma G) x (k x) (k x) w := by
        have hNear : (fun y => chartGamma G y w (k x)) =ᶠ[𝓝 x]
            (fun y => chartGamma G y (k x) w) :=
          hN.mono (fun y hy => hy.torsion w (k x))
        have deriv_eq (a b : SpaceTimeModel) :
            fderiv ℝ (fun y => chartGamma G y a b) x (k x) =
              fderiv ℝ (chartGamma G) x (k x) a b := by
          have H := ((h.Γ.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).clm_apply
            (hasFDerivAt_const b x)).fderiv
          simpa [ContinuousLinearMap.flip_apply] using
              congrArg (fun D : SpaceTimeModel →L[ℝ] SpaceTimeModel => D (k x)) H
        rw [← deriv_eq,← deriv_eq,hNear.fderiv_eq]
      rw [hS]
    rw [hC,sub_eq_iff_eq_add] at h₂
    change chartCovariantVectorSlot G acc x w = _ at h₁
    rw [h₁,h₂,map_add,map_add]
    dsimp only [A]
    abel
  have hRic := hScreen.ricci_trace hN hkk hkv
  change B U (chartR G x U (k x) (k x)) + B V (chartR G x V (k x) (k x)) = r at hRic
  have hsq := horizon_null_shape_square_is_screen_matrix_square B (k x) U V hScreen h.symm
    hkk hkv (A x).toLinearMap κ hAk hSym
  have hZ : 0 = -Matrix.trace (S*S)-r := by
    have hU := hSlot U
    have hV := hSlot V
    rw [hΘ,mul_zero] at hAcc
    have hSqr : B U (A x (A x U)) + B V (A x (A x V)) = Matrix.trace (S*S) := hsq.2
    linarith only [hAcc,hD,hU,hV,hRic,hSqr]
  obtain ⟨hS,hr⟩ := horizon_zero_trace_riccati_forces_zero S r hsq.1 hr hZ
  refine ⟨?_,hr⟩
  intro a ha b hb
  have hRead (i j : Fin 2) : B (e i) (A x (e j)) = 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) hS
  simp only [mem_insert_iff,mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · simpa only [e,Matrix.cons_val_zero] using hRead 0 0
  · simpa [e] using hRead 0 1
  · simpa [e] using hRead 1 0
  · simpa [e] using hRead 1 1

end
end EMClassification
#print axioms EMClassification.horizon_actual_null_screen_riccati
