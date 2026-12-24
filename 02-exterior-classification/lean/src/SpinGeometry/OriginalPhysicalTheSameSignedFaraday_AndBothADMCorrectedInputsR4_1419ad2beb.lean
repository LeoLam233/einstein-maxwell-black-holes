import C30RSeatSpin.OriginalPhysicalTheSameFinalTangentPairReadsItsTwoFiniteDiracFormsFromItsOneLiteralOriginalFourFieldArray
import C30RSeatSpin.OriginalPhysicalTheFourAxisPricesOfTheSameScaledMetricFaradayAndCorrectedKomarGiveTheNativeFinalFluxBudgetR2
import TOD2_FORWARD_KN_ACTUAL_THE_BIFURCATING_CHAMBER_OF_THE_ORIGINAL_ADM_CLOCK_HAS_THE_ACTUAL_RETIMED_UNCONTRACTED_COMPLEX_KOMAR_AND_FARADAY_TENSORS_AS_SMOOTH_ONE_SIDED_FIELDS_AT_THE_IDENTICAL_EDGE_M106

/-! Produce the precise four inputs of the original finite Dirac fields
in the same signed physical room. Fixed real charge phase and the actual
ADM-clock weights use the original Faraday/dual, Komar/dual and the two
actual primitive potentials. No vacuum/non-rotating assumption and no
new Hodge mark are introduced on the one-sided physical overlap. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 Recovery SpinClifford RestHarmonic ChartCovariance
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def actualFiniteSignedPhaseAndADMCorrectedInputs (F : Ix4→ChartBilinear) (α θ e b : ℝ) : Ix4→ChartBilinear :=
  ![Real.cos θ • F 0+(-Real.sin θ) • F 1,
    Real.sin θ • F 0+Real.cos θ • F 1,
    α • (F 2-(2:ℝ) • (e • F 0+b • F 1)),
    α • (F 3-(2:ℝ) • (e • F 1-b • F 0))]

private theorem actual_signed_phase_smooth_scale
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set SpaceModel}
    {a : SpaceModel→ℝ} {f : SpaceModel→Y}
    (as : ContDiffOn ℝ ∞ a O) (fs : ContDiffOn ℝ ∞ f O) :
    ContDiffOn ℝ ∞ (fun y=>a y • f y) O := by
  have point : (a • f)=(fun y=>a y • f y) := by
    funext y
    exact Pi.smul_apply _ _ y
  have h := as.smul fs
  rwa [point] at h

theorem the_same_signed_room_of_the_original_end_has_the_true_rotated_and_ADM_corrected_four_finite_Dirac_inputs
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ}(D:RestActualOriginalPhysicalEndReceipt H τ)
    (θ:ℝ) (O P:Set SpaceModel) (X:SpaceModel→M)
    (L:(y:SpaceModel)→(SpaceTimeModel→L[ℝ]TVec (X y)))
    (B:Ix4→SpaceModel→ChartBilinear) (e b:SpaceModel→ℝ)
    (Bs:∀i,ContDiffOn ℝ ∞ (B i) O) (es:ContDiffOn ℝ ∞ e O) (bs:ContDiffOn ℝ ∞ b O)
    (inside:∀y∈O∩P,X y∈H.outside)
    (pot:∀y∈O∩P,e y=D.electric (X y) ∧ b y=D.magnetic (X y))
    (read:∀y∈O∩P,∀i a c,
      let F:=H.F
      let G:=actualOrientedDual D.orientation H.g F
      let K:=actualOriginalKillingTensor H
      let KI:=actualOrientedDual D.orientation H.g K
      let raw:Ix4→ChartBilinear:= ![F (X y),G (X y),K (X y),KI (X y)]
      B i y a c=raw i (L y a) (L y c)) :
    let C:=fun (i:Ix4) y=>actualFiniteSignedPhaseAndADMCorrectedInputs (fun j=>B j y) D.a⁻¹ θ (e y) (b y) i
    (∀i,ContDiffOn ℝ ∞ (C i) O) ∧
    ∀y∈O∩P,∀i a c,C i y a c=actualSameFinalOriginalFourPhysicalFormSlots H D θ (X y) i (L y a) (L y c) := by
  intro C
  letI : NormedSpace ℝ ChartBilinear :=
    inferInstanceAs (NormedSpace ℝ (SpaceTimeModel→L[ℝ](SpaceTimeModel→L[ℝ]ℝ)))
  have eB (j:Ix4):ContDiffOn ℝ ∞ (fun y=>e y • B j y) O := actual_signed_phase_smooth_scale es (Bs j)
  have bB (j:Ix4):ContDiffOn ℝ ∞ (fun y=>b y • B j y) O := actual_signed_phase_smooth_scale bs (Bs j)
  have rgb (c:ℝ) {f:SpaceModel→ChartBilinear} (fs:ContDiffOn ℝ ∞ f O) :
      ContDiffOn ℝ ∞ (fun y=>c • f y) O :=
    actual_signed_phase_smooth_scale (contDiffOn_const (c:=c)) fs
  refine ⟨?_,?_⟩
  · intro i
    fin_cases i
    · exact (rgb (Real.cos θ) (Bs 0)).add (rgb (-Real.sin θ) (Bs 1))
    · exact (rgb (Real.sin θ) (Bs 0)).add (rgb (Real.cos θ) (Bs 1))
    · exact rgb D.a⁻¹ ((Bs 2).sub (rgb 2 ((eB 0).add (bB 1))))
    · exact rgb D.a⁻¹ ((Bs 3).sub (rgb 2 ((eB 1).sub (bB 0))))
  · intro y hy i a c
    let x : H.actualOutsideOpen := ⟨X y,inside y hy⟩
    let v := L y a
    let w := L y c
    let α := D.a⁻¹
    have ap : 0<α := inv_pos.mpr D.a0
    let H' := knActualInputAtPositiveMarkedStationaryClock H α ap
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α ap H.R
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let E₁:=fun z=>α*D.electric z
    let B₁:=fun z=>α*D.magnetic z
    let F:=H.F
    let G:=actualOrientedDual D.orientation H.g F
    let K:=actualOriginalKillingTensor H
    let Dk:=actualOrientedDual D.orientation H.g K
    let Fθ:=actualRecoveryUnrotateTensor F G (Real.cos θ) (-Real.sin θ)
    let Gθ:=actualOrientedDual D.orientation H.g Fθ
    have f : B 0 y a c=F (X y) v w := read y hy 0 a c
    have g : B 1 y a c=G (X y) v w := read y hy 1 a c
    have k : B 2 y a c=K (X y) v w := read y hy 2 a c
    have dk : B 3 y a c=Dk (X y) v w := read y hy 3 a c
    obtain ⟨ev,bv⟩ := pot y hy
    obtain ⟨rf,rg⟩ := the_same_original_Faraday_and_Hodge_rotate_on_any_pair_of_actual_physical_vectors_in_the_original_communication_domain
      D.orientation θ x v w
    have rk := kn_actual_the_true_retiming_of_the_original_input_scales_the_written_uncontracted_corrected_real_Killing_form_on_the_whole_spacetime_with_no_exception_for_stationary_fixed_points
      H D α ap (X y)
    have ik := kn_actual_the_retimed_original_Killing_field_and_its_actual_first_order_electric_and_magnetic_potentials_give_the_genuine_corrected_twist_two_form_one_power_of_the_same_clock
      H D α ap (X y)
    fin_cases i
    · change Real.cos θ*B 0 y a c+(-Real.sin θ)*B 1 y a c=Fθ (X y) v w
      rw [f,g]
      exact rf.symm
    · change Real.sin θ*B 0 y a c+Real.cos θ*B 1 y a c=Gθ (X y) v w
      rw [f,g]
      exact rg.symm
    · change α*(B 2 y a c-2*(e y*B 0 y a c+b y*B 1 y a c))=
        knActualPhysicalCorrectedRealTwo H' o E₁ B₁ (X y) v w
      rw [rk,k,f,g,ev,bv] <;> rfl
    · change α*(B 3 y a c-2*(e y*B 1 y a c-b y*B 0 y a c))=
        actualCorrectedTwistTwo H' o E₁ B₁ (X y) v w
      rw [ik,dk,g,f,ev,bv] <;> rfl

#print axioms the_same_signed_room_of_the_original_end_has_the_true_rotated_and_ADM_corrected_four_finite_Dirac_inputs
end
end EMClassification.Tod3.C30RSeatFlux
