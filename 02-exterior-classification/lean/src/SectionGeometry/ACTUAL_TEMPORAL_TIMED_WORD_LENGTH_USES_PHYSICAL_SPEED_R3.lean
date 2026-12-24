import TOD4_S1_ACTUAL_TEMPORAL_NATIVE_TIMED_CLOCK_CAP_R4

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification.Tod4
noncomputable section
set_option maxHeartbeats 420000

/-- Read the weighted length of a real native arc with its
unrescaled duration, leaving the concrete flow opaque. -/

theorem actualS1_native_timed_piece_length_from_widened_phase
    (G : Cov2) (O : Set SpaceTimeModel) (Ac : ContinuousOn (chartB G) O)
    (U : Set GeodesicState) (ρ : GeodesicState→ℝ)
    (sameSpeed : ∀ z∈U,ρ z=Real.sqrt (chartB G z.1 z.2 z.2))
    (inside : ∀ z∈U,z.1∈O) (fast : ∀ z∈U,1/4<chartB G z.1 z.2 z.2)
    (p : ActualS1TemporalTimedPiece U) :
    (1/2:ℝ)*p.b≤p.length ρ := by
  have hx (s : ℝ) (S : s∈Icc (0:ℝ) p.b) : p.x s∈O := inside (p.x s,p.v s) (p.phase s S)
  have hv (s : ℝ) (S : s∈Icc (0:ℝ) p.b) : 1/4<chartB G (p.x s) (p.v s) (p.v s) :=
    fast (p.x s,p.v s) (p.phase s S)
  have ℓ := actualS1_timed_auxiliary_piece_length_is_at_least_half_clock p G O Ac
    hx hv
  have E : p.length ρ=p.length (fun z=>Real.sqrt (chartB G z.1 z.2 z.2)) := by
    unfold ActualS1TemporalTimedPiece.length
    apply intervalIntegral.integral_congr
    intro s X
    have sP : s∈Icc (0:ℝ) p.b := by simpa only [uIcc_of_le p.b0.le] using X
    exact sameSpeed (p.x s,p.v s) (p.phase s sP)
  rw [←E] at ℓ
  simpa only [div_eq_mul_inv,one_div,one_mul,mul_comm] using ℓ

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_timed_piece_length_from_widened_phase