import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_KILLING_GROUP_ACTS_JOINTLY_CONTINUOUSLY_FOR_ALL_TIME_ON_THE_WHOLE_TRUE_SEPARATED_BIFURCATION_SURFACE_WITH_ITS_OWN_POINT_PROJECTION_AND_BOTH_CLOSED_HORIZON_LABELS
import TOD2_CORNER_ORIGINAL_NORMAL_ACTION_ACTUAL_EXP
import TOD6_ACTUAL_STATIONARY_EXP
import TOD6_OTHER_END_ACTUAL_C30R_THE_NATIVE_TRANSVERSE_EXPONENTIAL_OF_THE_ACTUAL_SINGLE_NULL_SHEET_HAS_THE_ORIGINAL_GAUSSIAN_NULL_RADIAL_ROW_ON_A_UNIFORM_SIGNED_NEIGHBORHOOD_WITHOUT_SUPPLYING_ANY_RADIAL_GEODESIC_OR_CHART_IVP_R4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable [MeasurableSpace M][BorelSpace M]
theorem any_true_stationary_translation_of_an_actual_separated_corner_carries_the_whole_original_two_normal_exponential_patch_to_the_independently_chosen_receiving_corner_even_when_the_label_and_scale_change
    {Y Z:Type*}[TopologicalSpace Y](H:ClassificationInput (M:=M) (S:=S))
    (L:Y→H.originalPhysicalSeparatedDoubleSurface)(K N:Y→SpaceTimeModel)(y₀:Y)(cont:ContinuousAt L y₀)
    (L':Z→H.originalPhysicalSeparatedDoubleSurface)(K' N':Z→SpaceTimeModel):
    let Q:=fun y:Y=>(L y).val.point;let Q':=fun y:Z=>(L' y).val.point
    let p:=Q y₀;let e:=extChartAt STModel p
    ContinuousAt (fun y=>chartForward p (Q y) (K y)) y₀→ContinuousAt (fun y=>chartForward p (Q y) (N y)) y₀→
    let j:=fun z:(ℝ×ℝ)×Y=>H.actualExpBase (originalCornerNormalPhase Q K N z.2 z.1.1 z.1.2)
    let j':=fun z:(ℝ×ℝ)×Z=>H.actualExpBase (originalCornerNormalPhase Q' K' N' z.2 z.1.1 z.1.2)
    ∃U:Set ((ℝ×ℝ)×Y),IsOpen U ∧ ((0:ℝ×ℝ),y₀)∈U ∧ ∀z∈U,
      (∃v,H.Flight 1 (originalCornerNormalPhase Q K N z.2 z.1.1 z.1.2) v) ∧ j z∈e.source ∧
      ∀(s:ℝ)(y:Z)(a:ℝ),0<a→H.originalDoubleKillingLabel s (L z.2)=L' y→
        H.g (Q z.2) (K z.2) (N z.2)=H.g (Q' y) (K' y) (N' y)→H.g (Q' y) (K' y) (N' y)≠0→
        H.framePush s (Q z.2) (K z.2)=a • K' y→(∃c:ℝ,H.framePush s (Q z.2) (N z.2)=c • N' y)→
        H.framePush s (Q z.2) (N z.2)=a⁻¹ • N' y ∧
        (∃v,H.Flight 1 (originalCornerNormalPhase Q' K' N' y (a*z.1.1) (a⁻¹*z.1.2)) v) ∧
        j' ((a*z.1.1,a⁻¹*z.1.2),y)=H.flow.eval s (j z):=by
  classical
  intro Q Q' p e posC negC j j'
  have qc:ContinuousAt Q y₀:=by
    have sc:Continuous (fun z:H.originalPhysicalSeparatedDoubleSurface=>z.val.point):=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
    exact sc.continuousAt.comp (f:=L) cont
  have ps:p∈e.source:=mem_extChartAt_source p
  have ec:ContinuousAt e p:=(continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds ps)
  obtain ⟨A⟩:=actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target (isOpen_extChartAt_target p) (Subset.refl _) (e p) (e.map_source ps)
  let z₀:(ℝ×ℝ)×Y:=((0,0),y₀)
  let data:=fun z:(ℝ×ℝ)×Y=>(e (Q z.2),z.1.1 • chartForward p (Q z.2) (K z.2)+z.1.2 • chartForward p (Q z.2) (N z.2))
  have ca:ContinuousAt (fun z:(ℝ×ℝ)×Y=>z.1.1) z₀:=(continuous_fst.comp continuous_fst).continuousAt
  have cb:ContinuousAt (fun z:(ℝ×ℝ)×Y=>z.1.2) z₀:=(continuous_snd.comp continuous_fst).continuousAt
  have project:Tendsto (Prod.snd:(ℝ×ℝ)×Y→Y) (𝓝 z₀) (𝓝 y₀):=continuous_snd.tendsto z₀
  have en:ContinuousAt (fun z:(ℝ×ℝ)×Y=>e (Q z.2)) z₀:=ec.tendsto.comp (qc.tendsto.comp project)
  have kp:ContinuousAt (fun z:(ℝ×ℝ)×Y=>chartForward p (Q z.2) (K z.2)) z₀:=posC.tendsto.comp project
  have np:ContinuousAt (fun z:(ℝ×ℝ)×Y=>chartForward p (Q z.2) (N z.2)) z₀:=negC.tendsto.comp project
  have dc:ContinuousAt data z₀:=en.prodMk ((ca.smul kp).add (cb.smul np))
  have center:data z₀=(e p,0):=by dsimp only [data,z₀,p];rw [zero_smul,zero_smul,add_zero]
  have accepted:∀ᶠ z:(ℝ×ℝ)×Y in 𝓝 z₀,data z∈A.domain:=dc (A.domain_open.mem_nhds (center.symm ▸ A.domain_mem))
  have near:∀ᶠ y in 𝓝 y₀,Q y∈e.source:=qc ((isOpen_extChartAt_source p).mem_nhds ps)
  have visits:∀ᶠ z:(ℝ×ℝ)×Y in 𝓝 z₀,(∃v,H.Flight 1 (originalCornerNormalPhase Q K N z.2 z.1.1 z.1.2) v) ∧ j z∈e.source:=by
    filter_upwards [accepted,project.eventually near] with z adm chart
    let o:=Q z.2;let k:=K z.2;let l:=N z.2
    let phase:=originalCornerNormalPhase Q K N z.2 z.1.1 z.1.2
    have write:phaseIn p phase=data z:=by
      apply Prod.ext
      · rfl
      · let D:SpaceTimeModel→L[ℝ]SpaceTimeModel:=chartForward p o
        change D (z.1.1 • k+z.1.2 • l)=z.1.1 • D k+z.1.2 • D l
        exact (D.map_add _ _).trans (congrArg₂ (·+·) (D.map_smul _ _) (D.map_smul _ _))
    have launch:phaseIn p phase∈A.domain:=by rw [write];exact adm
    have fly:=H.actualChartIVP_unitFlight p A (Subset.refl _) launch
    rw [show phaseOut p (phaseIn p phase)=phase from phaseOut_in p chart] at fly
    have trueArc:∃v,H.Flight 1 phase v:=⟨_,fly⟩
    have inChart:=H.horizon_actual_exp_of_physical_launch_same_chart p A (Subset.refl _) chart launch
    exact ⟨trueArc,inChart.1⟩
  obtain ⟨U,all,uo,uz⟩:=_root_.mem_nhds_iff.mp visits
  refine ⟨U,uo,uz,?_⟩
  intro z hz
  obtain ⟨real,chart⟩:=all hz
  refine ⟨real,chart,?_⟩
  intro s w a apos label paired nonzero plus minus
  let o:=Q z.2;let t:=Q' w
  let k:=K z.2;let n:=N z.2;let k':=K' w;let n':=N' w
  let metricAt:M→ChartBilinear:=fun q=>H.g q
  let G:ChartBilinear:=metricAt t
  have foot:H.flow.eval s o=t:=congrArg (fun u:H.originalPhysicalSeparatedDoubleSurface=>u.val.point) label
  have targets:metricAt (H.flow.eval s o)=metricAt t:=congrArg metricAt foot
  obtain ⟨c,minus⟩:=minus
  let A':SpaceTimeModel→L[ℝ]SpaceTimeModel:=H.framePush s o
  have val:G (a • k') (c • n')=G k' n':=by
    have pay:=H.framePush_pair s o k n
    change metricAt (H.flow.eval s o) (A' k) (A' n)=metricAt o k n at pay
    rw [targets,show A' k=a • k' from plus,show A' n=c • n' from minus] at pay
    exact pay.trans paired
  have factor:a*c*(G k' n')=G k' n':=calc
    a*c*(G k' n')=a*(c*(G k' n')):=mul_assoc a c _
    _=a*((G k') (c • n')):=congrArg (fun e:ℝ=>a*e) ((G k').map_smul c n').symm
    _=(a • G k') (c • n'):=rfl
    _=G (a • k') (c • n'):=congrArg (fun f:SpaceTimeModel→L[ℝ]ℝ=>f (c • n')) (G.map_smul a k').symm
    _=G k' n':=val
  have ab:a*c=1:=(mul_right_cancel₀ (show G k' n'≠0 from nonzero)) (factor.trans (one_mul (G k' n')).symm)
  have inv:c=a⁻¹:=mul_left_cancel₀ apos.ne' (ab.trans (mul_inv_cancel₀ apos.ne').symm)
  have lower:A' n=a⁻¹ • n':=inv ▸ minus
  let src:=originalCornerNormalPhase Q K N z.2 z.1.1 z.1.2
  let dst:=originalCornerNormalPhase Q' K' N' w (a*z.1.1) (a⁻¹*z.1.2)
  have moved:H.stationaryPhase s src=dst:=by
    apply Prod.ext
    · exact foot
    · change A' (z.1.1 • k+z.1.2 • n)=(a*z.1.1) • k'+(a⁻¹*z.1.2) • n'
      rw [map_add,map_smul,map_smul,show A' k=a • k' from plus,lower,smul_smul,smul_smul,mul_comm z.1.1 a,mul_comm z.1.2 a⁻¹]
  obtain ⟨last,path⟩:=real
  have arrival:=H.stationaryPhase_flight s path
  change H.Flight 1 (H.stationaryPhase s src) (H.stationaryPhase s last) at arrival
  rw [moved] at arrival
  refine ⟨lower,⟨_,arrival⟩,?_⟩
  change H.actualExpBase dst=H.flow.eval s (H.actualExpBase src)
  unfold ClassificationInput.actualExpBase
  rw [H.actualExpPhase_eq_of_true_flight path,H.actualExpPhase_eq_of_true_flight arrival];rfl
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.any_true_stationary_translation_of_an_actual_separated_corner_carries_the_whole_original_two_normal_exponential_patch_to_the_independently_chosen_receiving_corner_even_when_the_label_and_scale_change
