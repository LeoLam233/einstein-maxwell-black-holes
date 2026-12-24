import TOD2_NORM_ACTUAL_RAW_NULL_BASE_EXACT_R4

/-! At the original null limit, one closed parameter ball
gives the claimed zero- and first-word prices for actual
C-J and for the coefficients of ell. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 4150000

def normActualRawPhaseC (p:NormStationaryRawPhase) : TransverseMatrix :=
  normActualStationaryCAt p.1 p.2.1 (normStationaryRawPhaseMetric p)

def normActualRawPhaseEllRow (p:NormStationaryRawPhase) (i:Fin 2) (j k:Fin 3) : ℝ :=
  normActualStationaryEllCoeffAt p.1 p.2.1 (normStationaryRawPhaseMetric p) i j k

theorem norm_actual_C_and_ell_coeff_uniform_on_the_raw_null_phase :
    ∃d>0,∃C>0,∀{E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p:E→NormStationaryRawPhase) (x u:E),DifferentiableAt ℝ p x→
    ‖p x-normStationaryRawNullBase‖≤d→
      (∀i j:Fin 2,|normActualRawPhaseC (p x) i j-normPhysicalPlanarQuarterTurn i j|≤C*
        ‖p x-normStationaryRawNullBase‖ ∧
        |normActualRawPhaseC (p x) i j|≤C ∧
        |fderiv ℝ (fun y=>normActualRawPhaseC (p y) i j) x u|≤C*‖fderiv ℝ p x u‖) ∧
      ∀i j k,|normActualRawPhaseEllRow (p x) i j k|≤C ∧
        |fderiv ℝ (fun y=>normActualRawPhaseEllRow (p y) i j k) x u|≤C*‖fderiv ℝ p x u‖ := by
  let p₀ := normStationaryRawNullBase
  let S := {p:NormStationaryRawPhase|normStationaryRawSmoothCore p}
  have O : IsOpen S := norm_actual_stationary_raw_smooth_core_isOpen
  have pS : p₀∈S := norm_original_raw_null_base_in_smooth_core
  obtain ⟨d,d0,g⟩ := Metric.mem_nhds_iff.mp (O.mem_nhds pS)
  let r := d/2
  have r0 : 0<r := by unfold r;positivity
  let K := Metric.closedBall p₀ r
  have sub : K⊆S := fun q h=>g (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp h).trans_lt (by dsimp [r];linarith only [d0])))
  let I := (Fin 2×Fin 2)⊕(Fin 2×Fin 3×Fin 3)
  let A : I→NormStationaryRawPhase→ℝ := fun i=>match i with
    | .inl (j,k)=>(fun q=>normActualRawPhaseC q j k)
    | .inr (i,j,k)=>(fun q=>normActualRawPhaseEllRow q i j k)
  obtain ⟨U,V⟩ := norm_actual_stationary_C_ell_common_raw_smooth_domain
  have reg (i:I) : ContDiffOn ℝ ∞ (A i) S := by
    rcases i with ⟨j,k⟩|⟨i,j,k⟩
    · exact U j k
    · exact V i j k
  have Q (i:I) (q:NormStationaryRawPhase) (hq:q∈K) : ContDiffAt ℝ 1 (A i) q :=
    (((reg i) q (sub hq)).contDiffAt (O.mem_nhds (sub hq))).of_le (by simp)
  obtain ⟨C,c0,H,J⟩ := norm_actual_smooth_phase_family_uniform_bounds K p₀
    (Metric.mem_closedBall_self r0.le) (isCompact_closedBall _ _) (convex_closedBall _ _) A Q
  refine ⟨r,r0,C,c0,?_⟩
  intro E _ _ p x u dP hP
  have pt : p x∈K := Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hP)
  have base : normActualRawPhaseC p₀=normPhysicalPlanarQuarterTurn :=
    norm_original_raw_null_base_C_is_quarter_turn
  refine ⟨?_,?_⟩
  · intro i j
    have e := (H (Sum.inl (i,j)) (p x) pt).1
    change |normActualRawPhaseC (p x) i j-normActualRawPhaseC p₀ i j|≤C*‖p x-p₀‖ at e
    rw [base] at e
    exact ⟨e,(H (Sum.inl (i,j)) (p x) pt).2,J p x u dP pt (Sum.inl (i,j))⟩
  · intro i j k
    exact ⟨(H (Sum.inr (i,j,k)) (p x) pt).2,J p x u dP pt (Sum.inr (i,j,k))⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_C_and_ell_coeff_uniform_on_the_raw_null_phase
