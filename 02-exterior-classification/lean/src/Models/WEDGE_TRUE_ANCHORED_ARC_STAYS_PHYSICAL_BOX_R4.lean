import TOD2_WEDGE_ACTUAL_ANCHORED_PHASE_SCALED_PATH_R5

/-! Uniform closeness of the actual rescaled graph first
jet to the fixed equilibrium. The tolerance for spatial
displacement is chosen after T, so the frozen direction
(q−p)/T stays in the same physical comparison ball. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4650
set_option maxHeartbeats 3870000

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "X" => (E×ℝ)
local notation "J" => (ℝ×(X→L[ℝ]ℝ))
local notation "V" => (X×X×J)

theorem norm_actual_wedge_anchored_arc_stays_equilibrium_ball
    (T r l:ℝ) (T0:0<T) (r0:0<r) (l0:0<l)
    (f:X→ℝ) (W:Set X) (o:X) (j:J)
    (jet:∀x∈W,‖x-o‖<l→‖normOriginalWedgeFirstJet f x-j‖<r) :
    ∃ρ>0,∀p∈Metric.ball o ρ,∀q∈Metric.ball o ρ,
      ∀t∈Icc (0:ℝ) T,
        (1-t/T) • p+(t/T) • q∈W→
          normWedgeActualRescaledPath T p q f t∈Metric.ball (((0:X),o,j):V) r := by
  let ρ := min (min l r) (r*T/4)
  have ρ0 : 0<ρ := lt_min (lt_min l0 r0) (by positivity)
  refine ⟨ρ,ρ0,fun p hp q hq t ht hw=>?_⟩
  let s := t/T
  let x := (1-s) • p+s • q
  have a : 0≤s := div_nonneg ht.1 T0.le
  have b : s≤1 := (div_le_iff₀ T0).mpr (by simpa using ht.2)
  have dist : x∈Metric.ball o ρ := by
    have e := (convex_ball o ρ : Convex ℝ (Metric.ball o ρ)).segment_subset hp hq
    exact e (by exact ⟨1-s,s,sub_nonneg.mpr b,a,by ring,rfl⟩)
  have Dx : ‖x-o‖<ρ := by simpa only [Metric.mem_ball,dist_eq_norm] using dist
  have Jx := jet x hw (Dx.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have pb : ‖p-o‖<ρ := by simpa only [Metric.mem_ball,dist_eq_norm] using hp
  have qb : ‖q-o‖<ρ := by simpa only [Metric.mem_ball,dist_eq_norm] using hq
  have step : ‖q-p‖<r*T := calc
    _=‖(q-o)+(o-p)‖ := by congr 1;abel
    _≤‖q-o‖+‖o-p‖ := norm_add_le _ _
    _<ρ+ρ := by rw [norm_sub_rev o p];exact add_lt_add qb pb
    _≤r*T := by
      have e := min_le_right (min l r) (r*T/4)
      have h : 0<r*T := mul_pos r0 T0
      linarith only [e,h]
  have direction : ‖T⁻¹ • (q-p)‖<r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr T0),inv_mul_eq_div]
    exact (div_lt_iff₀ T0).mpr step
  apply Metric.mem_ball.mpr
  rw [dist_eq_norm]
  unfold normWedgeActualRescaledPath
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,max_lt_iff]
  have P := Dx.trans_le ((min_le_left (min l r) (r*T/4)).trans (min_le_right l r))
  rw [Prod.norm_def,max_lt_iff] at direction P Jx
  exact ⟨direction,P,Jx⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_wedge_anchored_arc_stays_equilibrium_ball
