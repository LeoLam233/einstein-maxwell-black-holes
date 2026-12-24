import C30RTod5EveryRindlerReceivingAngleIsActuallySmoothInTheExactRegisteredClockZeroSectionOfItsOwnCountedEnd

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

/-- Joint smoothness at any material time is read in a true strictly
positive receiving room. The radius is chosen after fixing the one
real time under consideration, and both axes are strictly positive.
The argument therefore includes the actually missing corner case. -/
theorem c30rTod5_the_same_mixed_end_angular_stationary_motion_is_jointly_smooth_at_every_real_time_in_its_literal_registered_angular_model
    {C K:Type*}[TopologicalSpace C][ChartedSpace Ω C][TopologicalSpace K]
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:OpenPartialHomeomorph Q (ℝ×C))(low l:ℝ)(low_le:low≤l)
    (target:e.target=Ioi low×ˢ(univ:Set C))
    (smooth:letI:=H.actualOrbitChartedSpace
      ContMDiffOn CutModel (RModel.prod PC) ∞ e e.source ∧
      ContMDiffOn (RModel.prod PC) CutModel ∞ e.symm e.target)
    (mark:C≃ₜK)(G:Ω×K→M)(κ η:ℝ)(ηp:0<η)
    (A:(i:K)→OriginalCountedPhysicalRindlerPatch H G κ i)
    (event:∀s>l,∀y:C,(N.product (0,e.symm (s,y))).val=
      G ((Real.exp (-s),Real.exp (-s)),mark y))
    (P:ℝ×C→C)(pc:Continuous P)
    (flights:∀r∈Ioo (0:ℝ) η,∀p:ℝ×C,(r*Real.exp (κ*p.1),r*Real.exp (-(κ*p.1)))∈truePositiveNormalSquare η→
      H.flow.eval p.1 (G ((r,r),mark p.2))=G ((r*Real.exp (κ*p.1),r*Real.exp (-(κ*p.1))),mark (P p))):
    ContMDiff (RModel.prod PC) PC ∞ P:=by
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  intro p
  let B:=A (mark (P p))
  let θ:=c30rTod5RindlerOnTheSameOriginalAngle mark B.θ
  let U:=mark ⁻¹' B.near
  let Y:=θ (P p)
  have Uo:IsOpen U:=B.open_near.preimage mark.continuous
  have h₀:P p∈U:=B.center
  have props:=c30rTod5_the_real_clock_zero_registration_makes_each_mixed_rindler_receiving_angle_smooth_at_every_label_it_reads
    N e low l low_le target smooth mark G κ B event
  let α:ℝ→E:=fun r=>originalErnstAngularCoordinateLift (r*Real.exp (κ*p.1)) (r*Real.exp (-(κ*p.1))) Y
  have ac:Continuous α:=by
    dsimp only [α,originalErnstAngularCoordinateLift]
    fun_prop
  have foot:c30rTod5LiftArmScreen Y∈B.U:=B.foot _ h₀
  have ax:α 0=c30rTod5LiftArmScreen Y:=by
    simp [α,originalErnstAngularCoordinateLift,c30rTod5LiftArmScreen]
  have axO:α 0∈B.O:=by rw [ax];exact B.in_chart foot
  have av:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),r∈Ioi (0:ℝ) ∧ r<η ∧ r<Real.exp (-l) ∧
      α r∈B.O ∧ r*Real.exp (κ*p.1)<η ∧ r*Real.exp (-(κ*p.1))<η:=by
    have v₀:∀ᶠ r:ℝ in 𝓝 (0:ℝ),r<η:=(isOpen_Iio.mem_nhds ηp)
    have v₁:∀ᶠ r:ℝ in 𝓝 (0:ℝ),r<Real.exp (-l):=(isOpen_Iio.mem_nhds (Real.exp_pos _))
    have cp:Continuous (fun r:ℝ=>r*Real.exp (κ*p.1)):=continuous_id.mul continuous_const
    have cm:Continuous (fun r:ℝ=>r*Real.exp (-(κ*p.1))):=continuous_id.mul continuous_const
    have r₀:0*Real.exp (κ*p.1)<η:=by rw [zero_mul];exact ηp
    have r₁:0*Real.exp (-(κ*p.1))<η:=by rw [zero_mul];exact ηp
    filter_upwards [self_mem_nhdsWithin,v₀.filter_mono nhdsWithin_le_nhds,v₁.filter_mono nhdsWithin_le_nhds,
      (ac.continuousAt.eventually (B.O.isOpen.eventually_mem axO)).filter_mono nhdsWithin_le_nhds,
      (cp.continuousAt.eventually (isOpen_Iio.eventually_mem r₀)).filter_mono nhdsWithin_le_nhds,
      (cm.continuousAt.eventually (isOpen_Iio.eventually_mem r₁)).filter_mono nhdsWithin_le_nhds] with r h hη hl ha hL hR
    exact ⟨h,hη,hl,ha,hL,hR⟩
  obtain ⟨r,rp,ru,rl,rO,rv,rW⟩:=av.exists
  let f:ℝ:= -Real.log r
  have ff:l<f:=by
    have q:=Real.log_lt_log rp rl
    rw [Real.log_exp] at q
    dsimp only [f]
    linarith only [q]
  have rr:Real.exp (-f)=r:=by rw [show -f=Real.log r from neg_neg _,Real.exp_log rp]
  let S₀:C→M:=fun y=>(N.product (0,e.symm (f,y))).val
  have Se (y:C):S₀ y=G ((r,r),mark y):=by
    simpa only [S₀,rr] using event f ff y
  have tar(y:C):(f,y)∈e.target:=by rw [target];exact ⟨low_le.trans_lt ff,mem_univ _⟩
  have qS:ContMDiff PC CutModel ∞ (fun y:C=>e.symm (f,y)):=by
    rw [←contMDiffOn_univ]
    exact smooth.2.comp (contMDiff_const.contMDiffOn.prodMk contMDiff_id.contMDiffOn) (fun y _=>tar y)
  have sS:ContMDiff PC STModel ∞ S₀:=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp (N.productSmooth.comp (contMDiff_const.prodMk qS))
  let J:ℝ×C→M:=fun w=>H.flow.eval w.1 (S₀ w.2)
  have jS:ContMDiff (RModel.prod PC) STModel ∞ J:=H.flow_smooth.comp
    (contMDiff_fst.prodMk (sS.comp contMDiff_snd))
  let F:ℝ×C→E:=fun w=>originalErnstAngularCoordinateLift (r*Real.exp (κ*w.1)) (r*Real.exp (-(κ*w.1))) (θ (P w))
  have Fo:F p∈B.O:=rO
  have F₀(w:ℝ×C):(F w) 0=r*Real.exp (κ*w.1):=by simp [F,originalErnstAngularCoordinateLift,eAxis]
  have F₁(w:ℝ×C):(F w) 1=r*Real.exp (-(κ*w.1)):=by simp [F,originalErnstAngularCoordinateLift,eAxis]
  have Fy(w:ℝ×C):((F w) 2,(F w) 3)=θ (P w):=by simp [F,originalErnstAngularCoordinateLift,eAxis]
  have Cθ:ContinuousAt (θ:C→Ω) (P p):=θ.continuousAt (props.1 h₀)
  have Cs:ContinuousAt (fun w:ℝ×C=>θ (P w)) p:=Cθ.comp (pc.continuousAt)
  have FC:ContinuousAt F p:=by
    have hi:Continuous (fun w:ℝ×C=>r*Real.exp (κ*w.1)):=continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
    have hj:Continuous (fun w:ℝ×C=>r*Real.exp (-(κ*w.1))):=continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_fst).neg))
    dsimp only [F,originalErnstAngularCoordinateLift]
    exact (((hi.continuousAt.smul continuousAt_const).add (hj.continuousAt.smul continuousAt_const)).add
      (Cs.fst.smul continuousAt_const)).add (Cs.snd.smul continuousAt_const)
  have positive(w:ℝ×C):0<(F w) 0 ∧0<(F w) 1:=by
    rw [F₀,F₁]
    exact ⟨mul_pos rp (Real.exp_pos _),mul_pos rp (Real.exp_pos _)⟩
  have sq:∀ᶠ w:ℝ×C in 𝓝 p,(r*Real.exp (κ*w.1),r*Real.exp (-(κ*w.1)))∈truePositiveNormalSquare η:=by
    have a:Continuous (fun w:ℝ×C=>r*Real.exp (κ*w.1)):=by fun_prop
    have b:Continuous (fun w:ℝ×C=>r*Real.exp (-(κ*w.1))):=by fun_prop
    filter_upwards [a.continuousAt.eventually (isOpen_Iio.eventually_mem rv),
      b.continuousAt.eventually (isOpen_Iio.eventually_mem rW)] with w h k
    exact ⟨⟨mul_pos rp (Real.exp_pos _),h⟩,⟨mul_pos rp (Real.exp_pos _),k⟩⟩
  have hM:∀ᶠ w:ℝ×C in 𝓝 p,P w∈U:=pc.continuousAt.eventually (Uo.eventually_mem h₀)
  have eq:(B.X ∘ F)=ᶠ[𝓝 p] J:=by
    filter_upwards [FC.eventually (B.O.isOpen.eventually_mem Fo),hM,sq] with w H₀ H₁ H₂
    have a₀:(B.θ.symm (θ (P w)))=mark (P w):=B.θ.left_inv (B.use H₁)
    have ex: B.X (F w)=G ((r*Real.exp (κ*w.1),r*Real.exp (-(κ*w.1))),mark (P w)):=by
      rw [(B.positive_room _ H₀ (positive w).1 (positive w).2).2.2.1,F₀,F₁,Fy,a₀]
    exact ex.trans ((flights r ⟨rp,ru⟩ w H₂).symm.trans (congrArg (H.flow.eval w.1) (Se w.2).symm))
  have j0:J p=B.X (F p):=eq.self_of_nhds.symm
  obtain ⟨v,V,own,_,vS⟩:=
    a_full_rank_actual_fermi_coordinate_writer_gives_a_smooth_ambient_inverse_of_the_same_physical_map_at_its_actual_source
      B.X (F p) (B.positive_room _ Fo (positive p).1 (positive p).2).1
  let β:E→L[ℝ]Ω:=(axisRead 2).prod (axisRead 3)
  let read:ℝ×C→Ω:=fun w=>β (v.symm (J w))
  have readback:∀ᶠ w:ℝ×C in 𝓝 p,v.symm (J w)=F w:=by
    filter_upwards [eq,FC.eventually own,FC.eventually (v.open_source.eventually_mem V)] with w a b c
    rw [←a]
    change v.symm (B.X (F w))=F w
    rw [b,v.left_inv c]
  have readp:read p=θ (P p):=by rw [show read p=β (v.symm (J p)) from rfl,readback.self_of_nhds];exact Fy p
  have vJ:ContMDiffAt STModel STModel ∞ v.symm (J p):=by rw [j0];exact vS
  have betaS:ContMDiff STModel PC ∞ (β:E→Ω):=contMDiff_iff_contDiff.mpr β.contDiff
  have ls:ContMDiffAt (RModel.prod PC) PC ∞ read p:=
    betaS.contMDiffAt.comp p (vJ.comp p jS.contMDiffAt)
  have Eo:IsOpen ((θ.symm ⁻¹' U) ∩ θ.target):=by
    rw [inter_comm]
    exact θ.continuousOn_symm.isOpen_inter_preimage θ.open_target Uo
  have loc:read p∈(θ.symm ⁻¹' U) ∩ θ.target:=by
    rw [readp]
    refine ⟨?_,θ.map_source (props.1 h₀)⟩
    change θ.symm (θ (P p))∈U
    rw [θ.left_inv (props.1 h₀)]
    exact h₀
  have ans:ContMDiffAt (RModel.prod PC) PC ∞ (θ.symm ∘ read) p:=
    ((props.2.2.contMDiffAt (Eo.mem_nhds loc))).comp p ls
  apply ans.congr_of_eventuallyEq
  filter_upwards [readback,hM] with w wR wU
  change P w=θ.symm (β (v.symm (J w)))
  rw [wR,show β (F w)=θ (P w) from Fy w,θ.left_inv (props.1 wU)]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_mixed_end_angular_stationary_motion_is_jointly_smooth_at_every_real_time_in_its_literal_registered_angular_model
