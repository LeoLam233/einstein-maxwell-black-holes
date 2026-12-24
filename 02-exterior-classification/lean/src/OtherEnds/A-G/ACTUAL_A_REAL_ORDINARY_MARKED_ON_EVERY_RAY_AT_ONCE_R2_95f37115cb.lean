import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_NATIVE_ZERO_AREA_HORIZON_AND_FRAME_CLOCK_PRODUCE_A_COMMON_DISK_OF_GENUINE_PHYSICAL_LONGITUDINAL_DERIVATIVES_PARALLEL_TO_THE_OWN_RADIAL_GENERATOR_R7
import TOD6_OTHER_END_ACTUAL_THE_SAME_AUTONOMOUS_PHYSICAL_MARKED_FRAME_EQUATION_PAYS_THE_EXACT_RADICAL_INITIAL_VELOCITY_AND_BOTH_COVARIANT_SCREEN_DERIVATIVES_FOR_THE_FIRST_DISK
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable [MeasurableSpace M] [BorelSpace M]

/-- The physical time derivative for each r times the same chosen
screen launch. No radial derivative or covariant derivative of K is
taken here. -/
theorem ClassificationInput.other_end_actual_real_ordinary_clock_is_radial_at_every_scaled_launch_from_its_marked_equation
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (hγ:Continuous γ) (L:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel)
    (lam:(q:M)→TVec q→L[ℝ]ℝ)
    (hH:∀ t:ℝ,γ t∈H.HplusClosed ∧ γ t∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hS:let b:=γ 0
      H.g b (L b) (L b)=0 ∧ H.g b (L b) (H.timeDirection b)≠0 ∧ H.g b (L b) (E 0 0)=0 ∧ H.g b (L b) (E 1 0)=0)
    (hJ:∀ p:M,γ 0∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame γ L E p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
      HasDerivAt Z (G (Z 0)) 0) :
    let v:=fun (a:ℝ×ℝ) (t:ℝ) => a.1 • E 0 t+a.2 • E 1 t
    ∃ δ>0,∀ a:ℝ×ℝ,‖a‖<δ → ∀ r∈Icc (0:ℝ) 1,
      let F:=fun t:ℝ => H.actualExpBase (γ t,r • v a t)
      let K:=(H.generatorActualTransportEnd ((γ 0,r • v a 0),L (γ 0))).2
      MDifferentiableAt RModel STModel F 0 ∧ ∃ c:ℝ,mfderiv RModel STModel F 0 (1:ℝ)=c • K := by
  let b:=fun _:Unit => γ 0
  let k:=fun _:Unit => L (γ 0)
  let U:=fun _:Unit => E 0 0
  let W:=fun _:Unit => E 1 0
  have hC (p:M) (hp:γ 0∈(extChartAt STModel p).source):=
    H.other_end_actual_original_marked_frame_ode_pays_the_screen_jacobi_initial_clock_and_radical_data γ L E lam p 0 (hJ p hp)
  obtain ⟨δ,hδ,hDisk⟩:=H.other_end_actual_original_horizon_supplies_the_compact_disk_of_true_time_derivatives_of_its_genuine_frame_screens
    b continuous_const k U W (fun _ => hH 0) (fun _ => hS) (fun _ => ⟨continuousAt_const,continuousAt_const⟩) (fun _ => γ)
    (fun _ => ⟨rfl,hγ.continuousAt,Eventually.of_forall (fun t:ℝ => (hH t).1),fun p hp => (hC p hp).1⟩)
    (fun _ => E 0) (fun _ => E 1) (fun _ => ⟨rfl,rfl⟩) (fun _ p hp => (hC p hp).2)
  refine ⟨δ,hδ,?_⟩
  intro a ha r hr
  have hnorm:‖r • a‖≤‖a‖:=by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1];exact mul_le_of_le_one_left (norm_nonneg a) hr.2
  have hd:=hDisk (r • a) (hnorm.trans_lt ha) ()
  have hu (t:ℝ):(r • a).1 • E 0 t+(r • a).2 • E 1 t=r • (a.1 • E 0 t+a.2 • E 1 t):=by
    change (r*a.1) • E 0 t+(r*a.2) • E 1 t=r • (a.1 • E 0 t+a.2 • E 1 t)
    rw [smul_add,smul_smul,smul_smul]
  let P: (ℝ→SpaceTimeModel)→Prop:=fun l =>
    let F:=fun t:ℝ => H.actualExpBase (γ t,l t)
    MDifferentiableAt RModel STModel F 0 ∧ ∃ c:ℝ,mfderiv RModel STModel F 0 (1:ℝ)=c • (H.generatorActualTransportEnd ((γ 0,l 0),L (γ 0))).2
  have hw:P (fun t:ℝ => (r • a).1 • E 0 t+(r • a).2 • E 1 t):=hd
  exact (congrArg P (funext hu)).mp hw

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_real_ordinary_clock_is_radial_at_every_scaled_launch_from_its_marked_equation
