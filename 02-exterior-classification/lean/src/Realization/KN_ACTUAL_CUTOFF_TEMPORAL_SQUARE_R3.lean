import TOD2_REALIZATION_KN_SIGNED_COLLAR_TEMPORAL_CROSSING_R3

/-! Actual original BL inverse norm of dτ+χ·ε(A/Δ−1)dr.
This keeps the real time correction temporal on its whole
interpolation annulus, including axes. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

def knCutoffRadialTimeCoefficient (P:Parameters) (ε χ r:ℝ) : ℝ :=
  χ*ε*(radialA P r/radialDelta P r-1)

def knOriginalTemporalRadialCovectorSquare (P:Parameters) (r s c:ℝ) : ℝ :=
  (-azimuthB P r s/radialDelta P r+radialDelta P r*c^2)/sigma P r s

theorem kn_actual_cutoff_temporal_covector_remains_timelike
    (P:Parameters) (ε χ r s:ℝ) (e:ε^2=1) (χ0:0≤χ) (χ1:χ≤1)
    (hr:outer P<r) (s0:0≤s) (s1:s≤1) :
    knOriginalTemporalRadialCovectorSquare P r s (knCutoffRadialTimeCoefficient P ε χ r)<0 := by
  obtain ⟨r0,Δ0,sg0,_,_⟩ := kn_original_bl_exterior_positivity_and_radial_cap P r s hr s0 s1
  have Sp : 0<sigma P r s := (sq_pos_of_pos r0).trans_le sg0
  have C : (knCutoffRadialTimeCoefficient P ε χ r)^2≤(knCutoffRadialTimeCoefficient P ε 1 r)^2 := by
    unfold knCutoffRadialTimeCoefficient
    simp only [mul_pow,one_mul]
    have hχ : χ^2≤1 := by
      have Q := pow_le_pow_left₀ χ0 χ1 2
      simpa only [one_pow] using Q
    have G : χ^2*ε^2≤ε^2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hχ (sq_nonneg ε)
    exact mul_le_mul_of_nonneg_right G (sq_nonneg _)
  have A : knOriginalTemporalRadialCovectorSquare P r s (knCutoffRadialTimeCoefficient P ε χ r)≤
      knOriginalTemporalRadialCovectorSquare P r s (knCutoffRadialTimeCoefficient P ε 1 r) := by
    unfold knOriginalTemporalRadialCovectorSquare
    gcongr
  have E : knOriginalTemporalRadialCovectorSquare P r s (knCutoffRadialTimeCoefficient P ε 1 r)=
      actualKNHorizonIncomingTimeNormSq P r s := by
    unfold knOriginalTemporalRadialCovectorSquare knCutoffRadialTimeCoefficient actualKNHorizonIncomingTimeNormSq
    rw [one_mul,mul_pow,e,one_mul]
    unfold azimuthB
    field_simp [Δ0.ne',Sp.ne']
    ring
  rw [E] at A
  have q : 3*P.M/4<r := by
    have G := (kn_original_root_exact_and_nonnegative P r).2.2
    linarith only [P.mass_pos,G,hr]
  exact A.trans_lt (kn_actual_angular_uniform_two_sided_temporal_collar P ε r s e q s1).1

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_cutoff_temporal_covector_remains_timelike