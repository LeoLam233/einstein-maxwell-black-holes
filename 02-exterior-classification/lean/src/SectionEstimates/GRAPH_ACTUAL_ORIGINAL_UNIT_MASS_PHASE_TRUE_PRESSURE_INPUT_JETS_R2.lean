import TOD4_TOD5_GRAPH_ACTUAL_ORIGINAL_MASS_PHASE_PRESERVES_SAME_ANNULAR_SLOTS_R4
import TOD4_GRAPH_ACTUAL_ORIGINAL_BARE_RECEIPT_NORMALIZED_ERNST_PAIR_ALL_ANNULAR_JETS_R2
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PARAMETER_FINITE_SLOT_ITERATED_JETS_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.RestHarmonic
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- In the physical mass units and one original duality phase,
the entire actual three-slot pressure input has one radius and
one finite-order annular jet budget. The inverse centre radius
is constant as a function of the annulus variable. -/
theorem actualOuter_original_unit_mass_phase_true_pressure_input_uniform_jets
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (pos : 0<D.sameADMMass) (q : ℂ) (q0 : Complex.normSq q=1) (N : ℕ) :
    let μ := D.sameADMMass
    let C := D.A.toPhysicalChart
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let F := (C.toActualMassUnits μ pos).toActualChargePhase q q0
    let ψ' := ψ ∘ restActualMassCoordinateDilation μ
    let E' := fun z=>F.ernst ψ' (restTimeWrittenSlice (τ/μ) z)
    let Φ' := fun z=>F.complexPotential (restTimeWrittenSlice (τ/μ) z)
    ∃ T≥2,∃ c≥1,∀ x : SpaceModel,T<‖x‖→
      let P := actualOuterTrueAnnularErnstInput E' Φ' x
      ContDiffOn ℝ ∞ P (ball 0 2) ∧
      ∀ y∈ball (0:SpaceModel) 2,∀ j,1≤j→j≤N→‖iteratedFDeriv ℝ j P y‖≤c^j := by
  intro μ C ψ F ψ' E' Φ'
  let E := fun z=>C.ernst ψ (restTimeWrittenSlice τ z)
  let Φ := fun z=>C.complexPotential (restTimeWrittenSlice τ z)
  let L := actualOuterSameReceiptMassPhaseSlots μ q
  let K := max 1 ‖L‖
  have K1 : 1≤K := le_max_left _ _
  have LK : ‖L‖≤K := le_max_right _ _
  obtain ⟨T,_T2,c,c1,J⟩ := actualOuter_bare_original_receipt_joint_annular_Ernst_pair_uniform_jets H τ D N
  have c0 : 0≤c := zero_le_one.trans c1
  have m0 : 0<μ := pos
  refine ⟨max 2 (T/μ),le_max_left _ _,K*c,?_,?_⟩
  · exact (show (1:ℝ)=1*1 by ring).trans_le (mul_le_mul K1 c1 zero_le_one (zero_le_one.trans K1))
  · intro x X P
    have raw : T<‖μ • x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos m0,mul_comm μ]
      exact (div_lt_iff₀ m0).mp ((le_max_right _ _).trans_lt X)
    let Q := actualOuterTrueAnnularErnstInput E Φ (μ • x)
    let f : SpaceModel → ℂ × ℂ := fun y=>(Q y).1
    let g : SpaceModel→ℝ := fun _=>‖μ • x‖⁻¹
    have Qpair : Q=(fun y=>(f y,g y)) := rfl
    have Pmap : P=L ∘ Q := by
      funext y
      exact actualOuter_original_receipt_same_rescaled_ernst_pressure_input H τ D pos q q0 x y
    have h := J (μ • x) raw
    have fs : ContDiffOn ℝ ∞ f (ball (0:SpaceModel) 2) := h.1
    have gs : ContDiffOn ℝ ∞ g (ball (0:SpaceModel) 2) := contDiffOn_const
    have QS : ContDiffOn ℝ ∞ Q (ball (0:SpaceModel) 2) := by
      rw [Qpair]
      exact fs.prodMk gs
    rw [Pmap]
    refine ⟨ContDiffOn.continuousLinearMap_comp L QS,fun y Y j j1 jN=>?_⟩
    have YN := isOpen_ball.mem_nhds Y
    have gj : ‖iteratedFDeriv ℝ j g y‖≤c^j := by
      unfold g
      rw [iteratedFDeriv_const_of_ne (by omega : j≠0),Pi.zero_apply,norm_zero]
      positivity
    have qj : ‖iteratedFDeriv ℝ j Q y‖≤c^j := by
      rw [Qpair]
      exact actualOuter_uniform_native_pair_jet_budget f g y j (c^j)
        (fs.contDiffAt YN) (gs.contDiffAt YN) (h.2 y Y j j1 jN) gj
    have kj : ‖L‖≤K^j :=
      LK.trans ((pow_one K).symm.trans_le (pow_le_pow_right₀ K1 j1))
    calc
      _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j Q y‖ :=
        actualOuter_same_mass_phase_slots_preserve_native_jet_budget μ q Q y j (QS.contDiffAt YN)
      _ ≤ K^j*c^j := mul_le_mul kj qj (norm_nonneg _) (pow_nonneg (zero_le_one.trans K1) _)
      _ = (K*c)^j := (mul_pow K c j).symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_original_unit_mass_phase_true_pressure_input_uniform_jets

