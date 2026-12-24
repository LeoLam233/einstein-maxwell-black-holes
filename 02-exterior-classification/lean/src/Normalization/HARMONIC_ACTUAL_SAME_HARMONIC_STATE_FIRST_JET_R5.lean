import TOD2_NORM_HARMONIC_ACTUAL_SAME_PHYSICAL_CUT_COFINAL_JET_R5
import TOD2_NORM_HARMONIC_ACTUAL_COFINAL_RELATIVE_FIRST_JET_R4
import TOD2_NORM_HARMONIC_ACTUAL_SAME_METRIC_FIRST_JET_UNDER_PULL_R7
import integration_tod3.RestActualPhysicalFiniteNewtonIteration

/-! Read the actual receiving data of the original stationary elliptic
system after a single true inverse. All 18 slots are from the same
literal physical chart and the same rest cut. -/
namespace EMClassification
open Set Filter Function Tod4
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.RestNewton EMClassification.Tod3.ChartCovariance
open scoped ContDiff Topology BigOperators NNReal
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 2600000 in
theorem norm_actual_same_physical_solved_harmonic_state_has_first_exterior_jet
    {Ω V:Set SpaceTimeModel} {P:RestActualOriginalStationaryFields Ω}
    (A:RestActualSolvedHarmonicShear P V) (u:Ix4→SpaceModel→ℝ) (δ η τ T:ℝ)
    (δ0:0<δ) (η0:0≤η) (small:η*normActualRestWholeShearBudget<1)
    (AC:A.coordinates=normActualRestWholeHarmonicCoordinates u)
    (Far:∃c:ℝ,normActualRestPhysicalFarCoordinates c⊆V)
    (U0:∀i,u i 0=0) (U:∀i,ContDiff ℝ 2 (u i))
    (G:∀i:Ix4,∀j:Ix3,∀x:SpaceModel,|graphDir (endUnitAxis j) (u i) x|≤η*normHarmonicRadius x^(-δ))
    (HH:∀i:Ix4,∀j k:Ix3,∀x:SpaceModel,
      |graphDir (endUnitAxis j) (graphDir (endUnitAxis k) (u i)) x|≤η*normHarmonicRadius x^(-(1+δ)))
    (K:SpaceModel→FourMatrix) (E B:SpaceModel→ℝ)
    (Rows:∀z:SpaceTimeModel,T<‖normOriginalRestDensitySpatialCL z‖→
      P.g z=K (normOriginalRestDensitySpatialCL z) ∧
      P.a z=E (normOriginalRestDensitySpatialCL z) ∧
      P.b z=B (normOriginalRestDensitySpatialCL z))
    (M:∀i j:Ix4,NormActualRestRelativeFirstJet (fun x=>K x i j) (originalRestFlatMetric i j) δ)
    (EM:NormActualRestRelativeFirstJet E 0 δ) (BM:NormActualRestRelativeFirstJet B 0 δ) :
    ∃ R:ℝ, (∀x:SpaceModel,R<‖x‖ → restTimeWrittenSlice τ x∈V) ∧
      ∀ k:RestPhysicalComponent,RestActualExteriorFirstJetRate (A.toPhysicalChart.state τ k) δ := by
  let J:=A.inverseChart
  let C:=A.toPhysicalChart
  let H:=normOriginalRestDensitySpatialCL
  let h:=restTimeWrittenSlice τ
  let Y:=H ∘ J ∘ h
  have I (z:SpaceTimeModel) (Z:z∈V) : normActualRestWholeHarmonicCoordinates u (J z)=z := by
    rw [←AC]
    exact A.rightInverse z Z
  obtain ⟨p,q,K₀,L₀,q1,K0,L0,MG,Jets⟩ :=
    norm_actual_same_small_harmonic_inverse_has_two_weighted_jets u δ η δ0.le η0 U0 U G HH
      V A.isOpen J A.inverseSmooth I small
  obtain ⟨R,D,R1,D0,width⟩ :=
    norm_actual_same_harmonic_spatial_inverse_reads_C1_and_cofinality J V A.isOpen A.inverseSmooth
      u U0 I Far p MG τ T q q1 (fun z Z=>(Jets z Z).1)
  have hf (x:SpaceModel) (X:R<‖x‖) : h x∈V := (width x X).1
  have S (x:SpaceModel) (X:R<‖x‖) : ‖x‖≤(1+(p:ℝ))*‖Y x‖ := (width x X).2.2.1
  have Dg (x:SpaceModel) (X:R<‖x‖) : DifferentiableAt ℝ Y x ∧ ‖fderiv ℝ Y x‖≤D :=
    (width x X).2.2.2
  have Rel (f:SpaceModel→ℝ) (a:ℝ) (Hf:NormActualRestRelativeFirstJet f a δ) :
      NormActualRestRelativeFirstJet (f ∘ Y) a δ :=
    norm_actual_same_cofinal_map_transports_relative_first_jet f Y a δ R (1+(p:ℝ)) D
      δ0.le (by positivity) D0 (zero_le_one.trans R1) Hf S Dg
  have JJet (i j:Ix4) : NormActualRestRelativeFirstJet (fun x=>axisRead i (fderiv ℝ J (h x) (eAxis j)))
      (axisRead i (eAxis j)) δ := by
    apply norm_actual_first_jet_of_inverse_jacobian_on_same_cut J h restSpatialToSpaceTime δ R K₀ L₀
      R1 δ0.le K0 L0 (fun x _=>rest_time_written_slice_hasFDerivAt τ x) _ i j
    intro x X
    have X₀ := hf x X
    have TJ := (A.inverseSmooth.contDiffAt (A.isOpen.mem_nhds X₀)).of_le (show (2:WithTop ENat)≤∞ by simp)
    have E := ((TJ.fderiv_right (m:=1) (by decide))).differentiableAt (by decide)
    have Jp := (Jets _ X₀).2
    rw [norm_actual_harmonic_same_slice_spatial_projection τ x] at Jp
    exact ⟨E,Jp⟩
  have Met (i j:Ix4) : NormActualRestRelativeFirstJet
      (fun x=>C.metric (h x) i j) (originalRestFlatMetric i j) δ := by
    rw [show C.metric=actualCoordinatePull J P.g from A.physical_chart_is_literal.1]
    exact norm_actual_same_metric_pull_relative_first_jet J h P.g (K ∘ Y) δ R δ0.le
      (fun x X=>(A.inverseSmooth.contDiffAt (A.isOpen.mem_nhds (hf x X))).differentiableAt (by simp))
      (fun x X=>(Rows (J (h x)) (width x X).2.1).1) (fun i j=>Rel _ _ (M i j)) JJet i j
  have Elec : NormActualRestRelativeFirstJet (fun x=>C.electric (h x)) 0 δ := by
    rw [show C.electric=P.a ∘ J from A.physical_chart_is_literal.2.2.1]
    exact norm_actual_rest_relative_first_jet_of_same_far_germ (E ∘ Y) _ 0 δ R (Rel E 0 EM)
      (fun x X=>(Rows (J (h x)) (width x X).2.1).2.1)
  have Magn : NormActualRestRelativeFirstJet (fun x=>C.magnetic (h x)) 0 δ := by
    rw [show C.magnetic=P.b ∘ J from A.physical_chart_is_literal.2.2.2.1]
    exact norm_actual_rest_relative_first_jet_of_same_far_germ (B ∘ Y) _ 0 δ R (Rel B 0 BM)
      (fun x X=>(Rows (J (h x)) (width x X).2.1).2.2)
  refine ⟨R,hf,?_⟩
  intro k
  rcases k with ⟨i,j⟩|m
  · exact norm_actual_rest_relative_first_jet_reads_perturbation _ _ δ (Met i j)
  · cases m
    · change RestActualExteriorFirstJetRate (fun x=>C.electric (h x)) δ
      simpa only [sub_zero] using norm_actual_rest_relative_first_jet_reads_perturbation _ _ δ Elec
    · change RestActualExteriorFirstJetRate (fun x=>C.magnetic (h x)) δ
      simpa only [sub_zero] using norm_actual_rest_relative_first_jet_reads_perturbation _ _ δ Magn

end
end EMClassification
#print axioms EMClassification.norm_actual_same_physical_solved_harmonic_state_has_first_exterior_jet

