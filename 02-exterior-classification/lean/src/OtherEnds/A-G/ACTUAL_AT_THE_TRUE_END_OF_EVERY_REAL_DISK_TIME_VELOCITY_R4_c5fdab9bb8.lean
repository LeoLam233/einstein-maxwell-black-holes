import TOD6_OTHER_END_ACTUAL_EVERY_TRUE_RADIAL_ORBIT_DISK_HAS_THE_SAME_BOUNDED_CLOCK_RATE_IN_THE_ORIGINAL_PHYSICAL_CHART_WITH_NO_AFFINE_BOX_OR_UNIDENTIFIED_TRANSFORMED_FIELDS_LEFT_R4
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_TWO_STAGE_EXPONENTIAL_TUBE_IS_SMOOTH_IN_THE_TRUE_ORIGINAL_GENERATOR_TIME_BOTH_SCREEN_COORDINATES_AND_TRANSVERSE_HEIGHT_ON_EACH_PHYSICAL_FRAME_ORBIT_R4
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_at_every_displaced_native_first_disk_point_the_written_transport_time_jet_and_base_time_jet_pay_the_same_clock_rate
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (hγ:Continuous γ) (L:(p:M)→TVec p)
    (E:Fin 2→ℝ→SpaceTimeModel) (lam:(p:M)→TVec p→L[ℝ]ℝ) (κ:ℝ)
    (hRate:H.OwnsRealRadialScreenDiskRate γ L E κ)
    (hDyn:let p:=γ 0;∀ t:ℝ,γ t∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame γ L E p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    let p:=γ 0
    let e:=extChartAt STModel p
    ∃ δ>0,∀ a:ℝ×ℝ,‖a‖<δ →
      let F:=H.originalMarkedOrbitDisk γ E a
      let K:=fun t:ℝ => chartForward p (F t) (H.originalMarkedOrbitRadial γ L E (a,t))
      F 0∈e.source ∧ ∃ J D:SpaceTimeModel,HasDerivAt (e ∘ F) J 0 ∧ HasDerivAt K D 0 ∧
        D+chartGamma (coordTensor H.g p) (e (F 0)) J (K 0)=κ • K 0 := by
  let p:=γ 0
  let e:=extChartAt STModel p
  obtain ⟨δ,hδ,hDisk⟩:=H.other_end_actual_whole_ordinary_screen_disk_realizes_its_central_rate_in_the_original_unrenormalized_spacetime_chart γ hγ L E lam κ hRate hDyn
  refine ⟨δ,hδ,?_⟩
  intro a ha
  let w:=fun t:ℝ => a.1 • E 0 t+a.2 • E 1 t
  let F:=H.originalMarkedOrbitDisk γ E a
  let K:=fun t:ℝ => chartForward p (F t) (H.originalMarkedOrbitRadial γ L E (a,t))
  let j:=fun q:ℝ×ℝ => e (H.actualExpBase (γ q.1,q.2 • w q.1))
  let V:=fun q:ℝ×ℝ => chartForward p (H.actualExpBase (γ q.1,q.2 • w q.1))
    (H.generatorActualTransportEnd ((γ q.1,q.2 • w q.1),L (γ q.1))).2
  have hLine:HasDerivAt (fun t:ℝ => (t,(1:ℝ))) ((1,0):ℝ×ℝ) 0:=(hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 (1:ℝ))
  have hBase(t:ℝ):H.actualExpBase (γ t,(1:ℝ) • w t)=F t:=by rw [one_smul]; rfl
  have hj(t:ℝ):j (t,1)=e (F t):=congrArg e (hBase t)
  have hv(t:ℝ):V (t,1)=K t:=by
    change chartForward p (H.actualExpBase (γ t,(1:ℝ) • w t)) (H.generatorActualTransportEnd ((γ t,(1:ℝ) • w t),L (γ t))).2=_
    rw [one_smul]; rfl
  obtain ⟨hSrc,hj₂,hV₂,hR⟩:=hDisk a ha 1 ⟨zero_le_one,le_refl _⟩
  let J:=fderiv ℝ j (0,1) (1,0)
  let D:=fderiv ℝ V (0,1) (1,0)
  have dJ:HasFDerivAt j (fderiv ℝ j (0,1)) (0,1):=(show DifferentiableAt ℝ j (0,1) from hj₂.differentiableAt (by norm_num)).hasFDerivAt
  have dV:HasFDerivAt V (fderiv ℝ V (0,1)) (0,1):=(show DifferentiableAt ℝ V (0,1) from hV₂.differentiableAt (by norm_num)).hasFDerivAt
  have eq:(fun t:ℝ => (t,(1:ℝ))) 0=((0:ℝ),(1:ℝ)):=rfl
  have h₁:HasDerivAt (fun t:ℝ => j (t,1)) J 0:=dJ.comp_hasDerivAt_of_eq 0 hLine eq
  have h₂:HasDerivAt (fun t:ℝ => V (t,1)) D 0:=dV.comp_hasDerivAt_of_eq 0 hLine eq
  refine ⟨(congrArg (fun q:M => q∈e.source) (hBase 0)).mp hSrc,J,D,
    h₁.congr_of_eventuallyEq (Eventually.of_forall (fun t:ℝ => (hj t).symm)),
    h₂.congr_of_eventuallyEq (Eventually.of_forall (fun t:ℝ => (hv t).symm)),?_⟩
  change D+chartGamma (coordTensor H.g p) (e (F 0)) J (K 0)=κ • K 0
  rw [←hj 0,←hv 0]
  exact hR
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_at_every_displaced_native_first_disk_point_the_written_transport_time_jet_and_base_time_jet_pay_the_same_clock_rate
