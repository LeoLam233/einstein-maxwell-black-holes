import TOD6_OTHER_END_ACTUAL_C30R_A_TRUE_FULL_RANGE_CLOCK_WITH_POSITIVE_GENERATOR_DERIVATIVE_IN_ITS_ACTUAL_CHART_YIELDS_THE_UNIQUE_SMOOTH_HORIZON_TIME_COORDINATE_INVERSE_R2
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

theorem actual_local_affine_reading_with_a_true_positive_clock_rate_produces_one_joint_smooth_two_sided_inverse
    {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (r:ℝ×Y→ℝ) (rt:ContDiffAt ℝ ∞ r (0,0)) (r0:r (0,0)=0)
    {b:ℝ} (db:HasDerivAt (fun t=>r (t,0)) b 0) (bp:0<b):
    ∃ u:Y×ℝ→ℝ, u (0,0)=0 ∧ ContDiffAt ℝ ∞ u (0,0) ∧
      (∀ᶠ s in 𝓝 (0:Y×ℝ),r (u s,s.1)=s.2) ∧
      (∀ᶠ s in 𝓝 (0:ℝ×Y),u (s.2,r s)=s.1):=by
  let f:((Y×ℝ)×ℝ)→ℝ:=fun z=>r (z.2,z.1.1)-z.1.2
  let Z:Set ((Y×ℝ)×ℝ):={z|f z=0}
  let o:Y×ℝ:=(0,0)
  have fc:ContDiffAt ℝ ∞ f (o,0):=by
    have cs:ContDiff ℝ ∞ (fun z:(Y×ℝ)×ℝ=>(z.2,z.1.1)):=by fun_prop
    exact (rt.comp (o,0) cs.contDiffAt).sub (contDiffAt_fst.snd)
  have f0:f (o,0)=0:=by simpa [f,o] using r0
  have rate : HasDerivAt (fun s:ℝ=>f (o,s)) b 0:=by simpa [f,o] using db
  have fd: fderiv ℝ f (o,0) (0,1)=b:=by
    have d:HasDerivAt (fun s:ℝ=>(o,s)) (0,1) 0:=(hasDerivAt_const (0:ℝ) o).prodMk (hasDerivAt_id' (0:ℝ))
    exact (((fc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 d).unique rate)
  obtain ⟨u,u0,uc,graph⟩:=a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates
    Z o 0 f fc f0 (fd.trans_ne bp.ne') (Eventually.of_forall fun _=>Iff.rfl)
  have ur:∀ᶠ s in 𝓝 o,r (u s,s.1)=s.2:=by
    have C:ContinuousAt (fun s:Y×ℝ=>(s,u s)) o:=continuousAt_id.prodMk uc.continuousAt
    have G:=C.tendsto.eventually (show ∀ᶠ z in 𝓝 (o,u o),z∈Z ↔ z.2=u z.1 by simpa only [u0] using graph)
    filter_upwards [G] with s hs
    exact sub_eq_zero.mp (hs.mpr rfl)
  have ru:∀ᶠ s in 𝓝 (0:ℝ×Y),u (s.2,r s)=s.1:=by
    have C:ContinuousAt (fun s:ℝ×Y=>((s.2,r s),s.1)) (0,0):=(continuousAt_snd.prodMk rt.continuousAt).prodMk continuousAt_fst
    have G:=C.tendsto.eventually (show ∀ᶠ z in 𝓝 (((0:Y),r (0,0)),(0:ℝ)),z∈Z ↔ z.2=u z.1 by simpa only [r0] using graph)
    filter_upwards [G] with s hs
    exact (hs.mp (show ((s.2,r s),s.1)∈Z from sub_self _)).symm
  exact ⟨u,u0,uc,ur,ru⟩
end
end EMClassification
#print axioms EMClassification.actual_local_affine_reading_with_a_true_positive_clock_rate_produces_one_joint_smooth_two_sided_inverse
