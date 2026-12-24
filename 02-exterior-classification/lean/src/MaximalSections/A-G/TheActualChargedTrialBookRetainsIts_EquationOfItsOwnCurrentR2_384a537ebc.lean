import C30RTod5TheOneActualChargedGaussianAngularFamilyHasItsOwnFullSupportMeasuredAtlasAndTheSameIntrinsicDriftForEverySmoothTrial
import C30RTod5TheLiteralChargedAngularScreenSuppliesItsSmoothTrueWeightedAdjointCoefficientsAndTheExactRawTwoColumnEquationR2
import C30RSeatEndsTheNativeChargedHorizonRoomsOfOneCountedZeroGravityEndRetainThePhysicalPositiveScreenAndTheirOriginalElectricAndMagneticReadingsInThatSameAtlasR2
import C30RSeatEndsAllOriginalChargedHorizonAngularGramsReadOneGenuineIntrinsicTangentMetricOnTheirOwnTrueGaussianScreen

namespace EMClassification.Tod4
open C30RSeatEnds WedgeEdge ClassificationInput Tod3.Recovery Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E₂" => LabelPlane
local notation "D" => SpaceTimeModel
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E₂)

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][Nonempty Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]
local notation "E₀" => (c30rTod5ActualSmoothAngularTrialFunctions (Y:=Y))

def c30rTod5ChargedIntrinsicScreenGram
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (x:Y):TangentSpace I₂ x→L[ℝ]TangentSpace I₂ x→L[ℝ]ℝ:=
  let e:=chartAt Ω x
  let d:=mfderiv I₂ I₂ e x
  let z:=chargedGaussianAngleInjection (e x)
  let p: TangentSpace I₂ x→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ ℝ).comp d
  let q: TangentSpace I₂ x→L[ℝ]ℝ:=(ContinuousLinearMap.snd ℝ ℝ ℝ).comp d
  p.smulRight ((A x).A.a z • p+(A x).A.b z • q)+
  q.smulRight ((A x).A.b z • p+(A x).A.c z • q)

def c30rTod5ChargedIntrinsicScreenDrift
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (x:Y):TangentSpace I₂ x→L[ℝ]ℝ:=
  let e:=chartAt Ω x
  (chargedPhysicalDrift (A x).A (chargedGaussianAngleInjection (e x))).comp (mfderiv I₂ I₂ e x)

theorem c30rTod5_the_two_original_charged_intrinsic_gram_spellings_are_identical
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (x:Y)(u v:TangentSpace I₂ x):
    c30rTod5ChargedIntrinsicScreenGram A x u v=actualOriginalChargedTangentGram A x u v:=by
  let e:=chartAt Ω x
  let d:=mfderiv I₂ I₂ e x
  let z:=chargedGaussianAngleInjection (e x)
  rw [actualOriginalChargedTangentGram,originalChargedAngularGram_apply]
  change (d u).1*((A x).A.a z*(d v).1+(A x).A.b z*(d v).2)+
    (d u).2*((A x).A.b z*(d v).1+(A x).A.c z*(d v).2)=
    chargedTrueScreenG (A x).A z (d u) (d v)
  unfold chargedTrueScreenG
  ring

theorem c30rTod5_the_original_charged_screen_is_positive_and_the_same_trial_current_pays_the_intrinsic_dual_identity
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:C30RTod5ActualChargedMeasuredTrialBook A)
    (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i)):
    (∀x v,v≠0→0<c30rTod5ChargedIntrinsicScreenGram A x v v) ∧
    ∀u:E₀,∀x v,c30rTod5ChargedIntrinsicScreenGram A x (B.current u x) v=
      (show ℝ from mfderiv I₂ I₁ u.val x v)+u.val x*c30rTod5ChargedIntrinsicScreenDrift A x v := by
  have key(x:Y):
      let e:=chartAt Ω x
      let h:=e x
      let z:=chargedGaussianAngleInjection h
      x∈e.source ∧ h∈Metric.ball h (A x).d ∧ z∈originalChargedGaussianWrittenRoom (A x).δ (A x).O := by
    intro e h z
    have v:h∈Metric.ball h (A x).d:=Metric.mem_ball_self (A x).positive.2
    refine ⟨mem_chart_source _ _,v,?_⟩
    have eq:actualSingleNullCollarRead z=(0,0,h):=by
      ext <;> simp [z,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
    rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,eq]
    have dp:=(A x).positive.1.trans_le (A x).width
    exact ⟨⟨neg_lt_zero.mpr dp,dp⟩,mem_univ _,(A x).ball (Metric.ball_subset_closedBall v)⟩
  have idD(x:Y)(w:TangentSpace I₂ x):
      let e:=chartAt Ω x
      mfderiv I₂ I₂ e.symm (e x) (mfderiv I₂ I₂ e x w)=w := by
    intro e
    have S:x∈e.source:=mem_chart_source _ _
    have F:=((contMDiffOn_chart (I:=I₂) (n:=∞) (x:=x)).contMDiffAt (e.open_source.mem_nhds S)).mdifferentiableAt (by simp)
    have R:=((contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=x)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source S))).mdifferentiableAt (by simp)
    have same:(e.symm∘e:Y→Y)=ᶠ[𝓝 x]id:=(e.open_source.eventually_mem S).mono (fun i I=>e.left_inv I)
    have d:=same.mfderiv_eq (I:=I₂) (I':=I₂)
    rw [mfderiv_id] at d
    exact (mfderiv_comp_apply x R F w).symm.trans (DFunLike.congr_fun d w)
  constructor
  · intro x v n
    let e:=chartAt Ω x
    let d:=mfderiv I₂ I₂ e x
    let z:=chargedGaussianAngleInjection (e x)
    have dn:d v≠0:=by
      intro R
      have back:=idD x v
      change mfderiv I₂ I₂ e.symm (e x) (d v)=v at back
      rw [R,map_zero] at back
      exact n back.symm
    have p:(0<(A x).A.a z)∧0<gncScreenDet ((A x).A.a z) ((A x).A.b z) ((A x).A.c z):=
      (owns x).2.2.2.2.2 z (key x).2.2
    have a:=c30rTod5_the_same_positive_first_screen_slot_and_determinant_make_its_two_dimensional_quadratic_strict
      ((A x).A.a z) ((A x).A.b z) ((A x).A.c z) p.1 p.2 (d v) dn
    rw [c30rTod5_the_two_original_charged_intrinsic_gram_spellings_are_identical,
      actualOriginalChargedTangentGram,originalChargedAngularGram_apply]
    change 0<chargedTrueScreenG (A x).A z (d v) (d v)
    exact a
  · intro u x v
    let e:=chartAt Ω x
    let d:=mfderiv I₂ I₂ e x
    let z:=chargedGaussianAngleInjection (e x)
    have read:d (B.current u x)=chargedNativePhysicalDriftVector (A x).A (u.val∘e.symm) (e x):=
      B.currentRead u x x (key x).1 (key x).2.1
    have q:= (the_true_native_angular_dual_is_the_unique_vector_paired_with_the_material_covector_on_its_own_screen
      (A x).A z (key x).2.2 (chargedNativePhysicalDriftOneForm (A x).A (u.val∘e.symm) (e x))
      (chargedNativePhysicalDriftVector (A x).A (u.val∘e.symm) (e x))).2 rfl (d v)
    have es:ContMDiffAt I₂ I₂ ∞ e x:=((contMDiffOn_chart (I:=I₂) (x:=x) (n:=∞)).contMDiffAt (e.open_source.mem_nhds (key x).1))
    have er:ContMDiffAt I₂ I₂ ∞ e.symm (e x):=
      ((contMDiffOn_chart_symm (I:=I₂) (x:=x) (n:=∞)).contMDiffAt (e.open_target.mem_nhds (e.map_source (key x).1)))
    have uS:ContMDiffAt I₂ I₁ ∞ (u.val∘e.symm) (e x):=(u.property _).comp _ er
    have near:(u.val∘e.symm)∘e=ᶠ[𝓝 x]u.val:=(e.open_source.eventually_mem (key x).1).mono
      (fun y Y=>congrArg u.val (e.left_inv Y))
    have uv:=mfderiv_comp_apply x (uS.mdifferentiableAt (by simp)) (es.mdifferentiableAt (by simp)) v
    rw [near.mfderiv_eq,mfderiv_eq_fderiv] at uv
    rw [c30rTod5_the_two_original_charged_intrinsic_gram_spellings_are_identical,
      actualOriginalChargedTangentGram,originalChargedAngularGram_apply]
    change chargedTrueScreenG (A x).A z (d (B.current u x)) (d v)=_
    rw [read,q]
    change fderiv ℝ (u.val∘e.symm) (e x) (d v)+(u.val (e.symm (e x)))*chargedPhysicalDrift (A x).A z (d v)=_
    rw [e.left_inv (key x).1]
    have uvd:(show ℝ from mfderiv I₂ I₁ u.val x v)=fderiv ℝ (u.val∘e.symm) (e x) (d v):=uv
    exact congrArg (fun t:ℝ=>t+u.val x*chargedPhysicalDrift (A x).A z (d v)) uvd.symm

/-- Keep the exact metric field as well as its area in the same book
chosen for the kernel. This is not a second metric or a second measure. -/
theorem c30rTod5_the_same_actual_charged_angular_book_can_be_chosen_with_its_literal_native_gram
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i):
    ∃ B:C30RTod5ActualChargedMeasuredTrialBook A,∀i z,
      B.B.metric i z=actualNHScreenCov (A i).A.a (A i).A.b (A i).A.c
        (chargedGaussianAngleInjection (c30rTod5ReadSameProductAngle z)) := by
  classical
  obtain ⟨B,chart,metric,target,density,fw,bk,μ,μf,read⟩:=
    the_written_nonnegative_flux_of_one_genuine_charged_horizon_may_use_a_single_finite_measure_from_its_own_complete_family_of_original_screen_cells A
  rw [←chart] at target density fw bk read
  have p':∀i z,z∈(B.chart i).target→0<B.realDensity i z:=fun i z h=>(density i z h).2
  have positive:μ.IsOpenPosMeasure:=⟨fun U Uo U₀=>
    (c30rTod5_the_one_original_angular_measure_is_positive_on_every_true_open_room_of_its_actual_metric_atlas B μ read p' U Uo U₀).ne'⟩
  have existsX(u:E₀):=c30rTod5_the_actual_first_order_stationary_drift_is_one_intrinsic_vector_in_every_angular_room_of_the_same_original_charged_horizon A u.val u.property
  choose X Xr using existsX
  exact ⟨⟨B,μ,μf,positive,fun i=>congrFun chart i,target,density,fw,bk,read,X,Xr⟩,metric⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_two_original_charged_intrinsic_gram_spellings_are_identical
#print axioms EMClassification.Tod4.c30rTod5_the_original_charged_screen_is_positive_and_the_same_trial_current_pays_the_intrinsic_dual_identity
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_charged_angular_book_can_be_chosen_with_its_literal_native_gram