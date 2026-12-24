import TOD2_NORM_RADIAL_KID_VANISHING_ENDPOINT

/-! In the zero-skew branch, integrate |T'|≤C r^(-1-α)|T|
from either endpoint. This finite-sup absorption works directly
in the raw finite product norm (no Hilbert/log differentiability
or inequality at a zero is needed). -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option maxRecDepth 3950
set_option maxHeartbeats 1550000

theorem norm_KID_relative_finite_tail_oscillation
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (T dT : ℝ→G) (R U α C : ℝ) (hR : 0<R) (hU : R≤U) (hα : 0<α) (hC : 0≤C)
    (small : C*(R^(-α:ℝ)/α)≤1/2)
    (tc : ContinuousOn T (Icc R U)) (dtc : ContinuousOn dT (Icc R U))
    (td : ∀r∈Ioo R U,HasDerivAt T (dT r) r)
    (price : ∀r∈Icc R U,‖dT r‖≤C*r^(-1-α:ℝ)*‖T r‖) :
    ∀r∈Icc R U,∀b∈Icc R U,‖T r‖≤2*‖T b‖ := by
  obtain ⟨s,hs,maxB⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc R U).Nonempty from ⟨R,le_rfl,hU⟩) tc.norm
  let B := ‖T s‖
  have B0 : 0≤B := norm_nonneg _
  have p (r : ℝ) (hr : r∈Icc R U) : ‖dT r‖≤C*B*r^(-1-α:ℝ) := by
    have w0 : 0≤r^(-1-α:ℝ) := Real.rpow_nonneg (hR.trans_le hr.1).le _
    have q : ‖T r‖≤B := maxB hr
    exact (price r hr).trans ((mul_le_mul_of_nonneg_left q (mul_nonneg hC w0)).trans_eq (by ring))
  have v := original_killing_radial_skew_variation T dT α R U C B hα hR hC B0 tc dtc td p
  intro r hr b hb
  have q := norm_add_le (T s-T b) (T b)
  rw [sub_add_cancel] at q
  have w : B≤C*B*(R^(-α:ℝ)/α)+‖T b‖ := q.trans (add_le_add (v s hs b hb) le_rfl)
  have sb := mul_le_mul_of_nonneg_right small B0
  have bw : B≤2*‖T b‖ := by nlinarith only [w,sb]
  exact (maxB hr).trans bw

theorem norm_KID_relative_limit_preserves_initial_nonzero
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (T dT : ℝ→G) (R α C : ℝ) (hR : 0<R) (hα : 0<α) (hC : 0≤C)
    (small : C*(R^(-α:ℝ)/α)≤1/2)
    (tc : ContinuousOn T (Ici R)) (dtc : ContinuousOn dT (Ici R))
    (td : ∀r≥R,HasDerivAt T (dT r) r)
    (price : ∀r≥R,‖dT r‖≤C*r^(-1-α:ℝ)*‖T r‖) :
    (∀r≥R,‖T r‖≤2*‖T R‖) ∧ ∀z:G,Tendsto T atTop (𝓝 z)→‖T R‖≤2*‖z‖ := by
  have fin (U : ℝ) (hU : R≤U) :=
    norm_KID_relative_finite_tail_oscillation T dT R U α C hR hU hα hC small
      (tc.mono (fun _ h=>h.1)) (dtc.mono (fun _ h=>h.1))
      (fun r hr=>td r hr.1.le) (fun r hr=>price r hr.1)
  refine ⟨fun r hr=>fin r hr r ⟨hr,le_rfl⟩ R ⟨le_rfl,hr⟩,fun z hz=>?_⟩
  exact ge_of_tendsto (hz.norm.const_mul (2:ℝ))
    ((eventually_ge_atTop R).mono (fun r hr=>fin r hr R ⟨le_rfl,hr⟩ r ⟨hr,le_rfl⟩))

end
end EMClassification
#print axioms EMClassification.norm_KID_relative_finite_tail_oscillation
#print axioms EMClassification.norm_KID_relative_limit_preserves_initial_nonzero

