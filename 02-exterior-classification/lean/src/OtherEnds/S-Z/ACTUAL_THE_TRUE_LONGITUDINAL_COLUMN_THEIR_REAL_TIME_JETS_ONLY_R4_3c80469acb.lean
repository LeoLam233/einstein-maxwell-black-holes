import TOD6_OTHER_END_ACTUAL_THE_REAL_TIME_DERIVATIVE_OF_THE_ORIGINAL_LINEAR_SCREEN_DISK_IS_THE_NATIVE_EXPONENTIAL_JACOBIAN_APPLIED_TO_THE_ACTUAL_INCOMING_VELOCITY_AND_BOTH_SCREEN_DERIVATIVES_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The input family may be only a topological compact fiber. No transverse
derivative in its label is taken. The only differentiated curves are the
physically moving screen vectors on their own real generator. -/
theorem ClassificationInput.other_end_actual_native_time_column_is_continuous_in_the_rough_incoming_frame_from_its_true_longitudinal_jets
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P]
    (γ:P→ℝ→M) (U W:(y:P)→(s:ℝ)→TVec (γ y s)) (x:P) (p:M)
    (hp:γ x 0∈(extChartAt STModel p).source) (hb:ContinuousAt (fun y:P => γ y 0) x)
    (hu:ContinuousAt (fun y:P => chartForward p (γ y 0) (U y 0)) x)
    (hw:ContinuousAt (fun y:P => chartForward p (γ y 0) (W y 0)) x)
    (v du dw:P→SpaceTimeModel) (hv:ContinuousAt v x) (hdu:ContinuousAt du x) (hdw:ContinuousAt dw x)
    (hjet:∀ y:P,γ y 0∈(extChartAt STModel p).source → ContinuousAt (γ y) 0 ∧
      HasDerivAt (fun s:ℝ => (extChartAt STModel p) (γ y s)) (v y) 0 ∧
      HasDerivAt (fun s:ℝ => chartForward p (γ y s) (U y s)) (du y) 0 ∧
      HasDerivAt (fun s:ℝ => chartForward p (γ y s) (W y s)) (dw y) 0) :
    let F:=fun (a:ℝ×ℝ) (y:P) (s:ℝ) => H.actualExpBase (γ y s,a.1 • U y s+a.2 • W y s)
    ContinuousAt (fun q:(ℝ×ℝ)×P => chartForward p (F q.1 q.2 0) (mfderiv RModel STModel (F q.1 q.2) 0 (1:ℝ))) (0,x) := by
  dsimp only
  let e:=extChartAt STModel p
  let b:=fun y:P => γ y 0
  let z:(ℝ×ℝ)×P:=(0,x)
  let ba:=fun q:(ℝ×ℝ)×P => b q.2
  let u:=fun q:(ℝ×ℝ)×P => q.1.1 • U q.2 0+q.1.2 • W q.2 0
  let χ:=fun q:(ℝ×ℝ)×P => phaseIn p (ba q,u q)
  let E:=fun q:(ℝ×ℝ)×P => (v q.2,q.1.1 • du q.2+q.1.2 • dw q.2)
  have hb₀:ContinuousAt b x:=hb
  have hba:ContinuousAt ba z:=ContinuousAt.comp (g:=b) (f:=fun q:(ℝ×ℝ)×P => q.2) hb₀ (continuous_snd.continuousAt (x:=z))
  have h₁:ContinuousAt (fun q:(ℝ×ℝ)×P => q.1.1) z:=continuous_fst.fst.continuousAt
  have h₂:ContinuousAt (fun q:(ℝ×ℝ)×P => q.1.2) z:=continuous_fst.snd.continuousAt
  have hz:= (h₁.smul (hu.comp (f:=Prod.snd) continuous_snd.continuousAt)).add (h₂.smul (hw.comp (f:=Prod.snd) continuous_snd.continuousAt))
  have hDir:ContinuousAt (fun q:(ℝ×ℝ)×P => chartForward p (ba q) (u q)) z:= by
    apply hz.congr_of_eventuallyEq
    filter_upwards [] with q
    change chartForward p (ba q) (q.1.1 • U q.2 0+q.1.2 • W q.2 0)=_
    exact ((chartForward p (ba q)).map_add _ _).trans (congrArg₂ (·+·) ((chartForward p (ba q)).map_smul _ _) ((chartForward p (ba q)).map_smul _ _))
  have hc:ContinuousAt χ z:=(((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hp)).comp (f:=ba) hba).prodMk hDir
  obtain ⟨A⟩:=actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target (isOpen_extChartAt_target p) (Subset.refl _) (e (b x)) (e.map_source hp)
  have hA:χ z∈A.domain:=by
    change (e (b x),chartForward p (b x) ((0:ℝ) • U x 0+(0:ℝ) • W x 0))∈A.domain
    rw [zero_smul,zero_smul,zero_add,(chartForward p (b x)).map_zero]
    exact A.domain_mem
  have hJ:ContDiffAt ℝ (1+1) A.exp (χ z):=(A.joint_regular hA).snd
  have hD:ContinuousAt (fun q:(ℝ×ℝ)×P => fderiv ℝ A.exp (χ q)) z:=hJ.fderiv_right_succ.continuousAt.comp (f:=χ) hc
  have hE:ContinuousAt E z:=(hv.comp (f:=Prod.snd) continuous_snd.continuousAt).prodMk
    ((h₁.smul (hdu.comp (f:=Prod.snd) continuous_snd.continuousAt)).add (h₂.smul (hdw.comp (f:=Prod.snd) continuous_snd.continuousAt)))
  apply (hD.clm_apply hE).congr_of_eventuallyEq
  filter_upwards [hc.preimage_mem_nhds (A.domain_open.mem_nhds hA),hba.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hp)] with q hq hs
  obtain ⟨hγ,hx,hU,hW⟩:=hjet q.2 hs
  exact (H.other_end_actual_native_longitudinal_screen_column_is_the_true_geodesic_phase_jacobian_of_its_incoming_clock_and_native_frame_jets
    (γ q.2) 0 p hs hγ (U q.2) (W q.2) q.1.1 q.1.2 (v q.2) (du q.2) (dw q.2) hx hU hW A hq).2

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_time_column_is_continuous_in_the_rough_incoming_frame_from_its_true_longitudinal_jets
