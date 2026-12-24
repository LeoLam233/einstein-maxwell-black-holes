import TOD6_OTHER_END_ACTUAL_THE_REAL_MARKED_ORBIT_IS_SMOOTH_TO_EVERY_ORDER_IN_ORIGINAL_TIME_IN_ALL_ITS_PHYSICAL_CHARTS_FROM_THE_ACTUAL_AUTONOMOUS_EQUATION_ITSELF_R2
import TOD6_OTHER_END_ACTUAL_THE_GENUINE_FIRST_EXPONENTIAL_AND_ITS_OWN_PARALLEL_NULL_INITIAL_VELOCITY_HAVE_A_JOINTLY_SMOOTH_ORIGINAL_CHART_READING_TO_EVERY_ORDER_AT_ONCE
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Genuine simultaneous two-jets on every radial parameter in [0,1] in
the same physical chart, with widths derived at its true incoming orbit. -/
theorem ClassificationInput.other_end_actual_pair_of_closed_radial_two_jets_comes_from_the_true_marked_orbit_and_physical_transport
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (hγ:Continuous γ) (L:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel)
    (lam:(q:M)→TVec q→L[ℝ]ℝ) (p:M) (s:ℝ) (hs:γ s∈(extChartAt STModel p).source)
    (hJ:∀ t:ℝ,γ t∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame γ L E p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    let u:=fun (t:ℝ) (w:ℝ×ℝ) => w.1 • E 0 t+w.2 • E 1 t
    let F:=fun (t:ℝ) (w:ℝ×ℝ) => H.actualExpBase (γ t,u t w)
    let K:=fun (t:ℝ) (w:ℝ×ℝ) => (H.generatorActualTransportEnd ((γ t,u t w),L (γ t))).2
    let e:=extChartAt STModel p
    ∃ ε>0,∀ a:ℝ×ℝ,‖a‖<ε → ∀ r∈Icc (0:ℝ) 1,
      ContDiffAt ℝ (1+1) (fun q:ℝ×ℝ => e (F q.1 (q.2 • a))) (s,r) ∧
      ContDiffAt ℝ (1+1) (fun q:ℝ×ℝ => chartForward p (F q.1 (q.2 • a)) (K q.1 (q.2 • a))) (s,r) := by
  let Z:=writtenOriginalMarkedFrame γ L E p
  have hZ:ContDiffAt ℝ ∞ Z s:=H.other_end_actual_owned_real_generator_and_both_screen_slots_are_jointly_smooth_in_original_time_on_each_true_chart γ hγ L E lam p s hs hJ
  let e:=extChartAt STModel p
  let z:(ℝ×ℝ)×ℝ:=(0,s)
  let b:=fun q:(ℝ×ℝ)×ℝ => γ q.2
  let u:=fun q:(ℝ×ℝ)×ℝ => q.1.1 • E 0 q.2+q.1.2 • E 1 q.2
  let k:=fun q:(ℝ×ℝ)×ℝ => L (b q)
  let f:=fun q:(ℝ×ℝ)×ℝ => H.actualExpBase (b q,u q)
  let K:=fun q:(ℝ×ℝ)×ℝ => (H.generatorActualTransportEnd ((b q,u q),k q)).2
  let Y:=fun q:(ℝ×ℝ)×ℝ => (e (f q),chartForward p (f q) (K q))
  have hb:ContinuousAt b z:=hγ.continuousAt.comp (f:=Prod.snd) continuous_snd.continuousAt
  have hB:ContDiffAt ℝ ∞ (fun q:(ℝ×ℝ)×ℝ => e (b q)) z:=hZ.fst.fst.comp (f:=Prod.snd) z contDiffAt_snd
  have hk:ContDiffAt ℝ ∞ (fun q:(ℝ×ℝ)×ℝ => chartForward p (b q) (k q)) z:=hZ.fst.snd.comp (f:=Prod.snd) z contDiffAt_snd
  have hU:ContDiffAt ℝ ∞ (fun q:(ℝ×ℝ)×ℝ => chartForward p (b q) (u q)) z:=by
    have h₁:ContDiffAt ℝ ∞ (fun q:(ℝ×ℝ)×ℝ => q.1.1) z:=contDiffAt_fst.fst
    have h₂:ContDiffAt ℝ ∞ (fun q:(ℝ×ℝ)×ℝ => q.1.2) z:=contDiffAt_fst.snd
    apply ((h₁.smul (hZ.snd.fst.comp (f:=Prod.snd) z contDiffAt_snd)).add (h₂.smul (hZ.snd.snd.comp (f:=Prod.snd) z contDiffAt_snd))).congr_of_eventuallyEq
    filter_upwards [] with q
    let A:SpaceTimeModel→L[ℝ]SpaceTimeModel:=chartForward p (b q)
    exact (A.map_add (q.1.1 • E 0 q.2) (q.1.2 • E 1 q.2)).trans (congrArg₂ (·+·) (A.map_smul q.1.1 (E 0 q.2)) (A.map_smul q.1.2 (E 1 q.2)))
  have h₀:u z=0:=by change (0:ℝ) • _+(0:ℝ) • _=0;rw [zero_smul,zero_smul,zero_add]
  have hY:ContDiffAt ℝ (1+1) Y z:= (H.other_end_actual_moving_physical_base_and_radially_parallel_generator_have_an_infinite_order_native_chart_germ b u k z p hs hb h₀ hB hU hk).2.of_le (by simp)
  have hNear:∀ᶠ w:ℝ×ℝ in 𝓝 0,ContDiffAt ℝ (1+1) Y (w,s):=
    (continuousAt_id.prodMk (continuousAt_const (y:=s))).tendsto.eventually (hY.eventually (by norm_num))
  obtain ⟨ε,hε,hE⟩:=Metric.mem_nhds_iff.mp hNear
  refine ⟨ε,hε,?_⟩
  intro a ha r hr
  have hnorm:‖r • a‖≤‖a‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
    exact mul_le_of_le_one_left (norm_nonneg a) hr.2
  have hAt:ContDiffAt ℝ (1+1) Y (r • a,s):=hE (by simpa only [Metric.mem_ball,dist_zero_right] using hnorm.trans_lt ha)
  let I:=fun q:ℝ×ℝ => (q.2 • a,q.1)
  have hI:ContDiffAt ℝ (1+1) I (s,r):=(contDiffAt_snd.smul contDiffAt_const).prodMk contDiffAt_fst
  have hComp:ContDiffAt ℝ (1+1) (Y ∘ I) (s,r):=hAt.comp (f:=I) (s,r) hI
  exact ⟨hComp.fst,hComp.snd⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_pair_of_closed_radial_two_jets_comes_from_the_true_marked_orbit_and_physical_transport
