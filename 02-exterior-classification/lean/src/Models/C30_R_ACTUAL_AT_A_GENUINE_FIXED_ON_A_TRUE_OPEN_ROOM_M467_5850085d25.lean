import TOD6_ACTUAL_STATIONARY_EXP
import GEODESIC_ACTUAL_NORMAL_BOX
import GEODESIC_ACTUAL_STATIONARY_ACCELERATION_R4
import TOD4_WRITTEN_STATIONARY_JETS_R2
import TOD4_ACTUAL_EXTERIOR_ONE_R6
import integration_tod3.StationaryActualBoxKilling

/-! A Killing one-jet in the original ambient spacetime, with no boundary
regularity of a maximal section. Vanishing Komar at a fixed event first
gives the zero velocity derivative in the actual written chart. Then
differentiate stationary geodesic equivariance at that one time: both
entries of the transported launch have zero derivative, so the same
generator vanishes at every point in the true original normal room.
No global isometry extension or spacetime analyticity is used. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4 ClassificationInput GeodesicPath ChartCovariance StationaryRicci
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_zero_original_Killing_value_and_zero_Komar_at_the_same_physical_event_pay_the_zero_actual_written_first_jet
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (tp:H.T p=0)
    (kp:∀v w:TVec p,actualOriginalKillingTensor H p v w=0):
    let z:=extChartAt STModel p p
    writtenGenerator H.flow p z=0 ∧ fderiv ℝ (writtenGenerator H.flow p) z=0 := by
  intro z
  let e:=extChartAt STModel p
  let g:=coordTensor H.g p
  let V:=writtenGenerator H.flow p
  have pS:p∈e.source:=mem_extChartAt_source p
  have zT:z∈e.target:=e.map_source pS
  have back:e.symm z=p:=e.left_inv pS
  have vz:V z=0:=by
    have a:=writtenGenerator_eq_actual H p z zT
    change V z=chartForward p (e.symm z) (H.T (e.symm z)) at a
    rw [back,tp,map_zero] at a
    exact a
  have vk:=H.norm_original_true_written_killing p zT
  change ContDiffAt ℝ 2 V z ∧ normKillingNear g V z at vk
  have kv:actualOriginalKillingTensor H p=0:=by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact kp u v
  have cols(i j:Ix4):chartB g z (fderiv ℝ V z (eAxis i)) (eAxis j)=0:=by
    have eq:=writtenKillingTwo_eq_twoNabla g V z (actualMetricConnectionAt H.g H.g_smooth H.lorentz p z zT)
      (vk.1.differentiableAt (by decide)) vk.2 i j
    have sk:=actualKillingTwo_is_exteriorOne H p z zT i j
    change coordTensor (actualOriginalKillingTensor H) p z i j=writtenKillingTwo g V z i j at sk
    have kcoord:coordTensor (actualOriginalKillingTensor H) p z i j=0:=by
      unfold coordTensor
      change actualOriginalKillingTensor H (e.symm z)
        (mfderiv STModel STModel e.symm z (eAxis i)) (mfderiv STModel STModel e.symm z (eAxis j))=0
      rw [back,kv] <;> rfl
    rw [←sk,kcoord,normChartNabla,vz,map_zero,add_zero] at eq
    linarith only [eq]
  have col(i:Ix4):fderiv ℝ V z (eAxis i)=0:=by
    let a:=fderiv ℝ V z (eAxis i)
    have all(w:E):chartB g z a w=0:=by
      rw [←sum_smul_eAxis w,map_sum]
      exact Finset.sum_eq_zero (fun j _=>by rw [map_smul,show chartB g z a (eAxis j)=0 from cols i j,smul_zero])
    apply H.chartNondegenerate p pS
    intro u
    rw [show chartB g z (chartForward p p u) a=chartB g z a (chartForward p p u) from
      chartB_symm H.g H.lorentz p z _ _,all,map_zero]
  refine ⟨vz,ContinuousLinearMap.ext fun w=>?_⟩
  change fderiv ℝ V z w=0
  rw [←sum_smul_eAxis w,map_sum]
  exact Finset.sum_eq_zero (fun i _=>by rw [map_smul,col i,smul_zero])

theorem kn_actual_the_original_Killing_zero_one_jet_at_one_event_gives_zero_on_a_genuine_open_normal_room
    (H:ClassificationInput (M:=M) (S:=S)) (p:M)
    (zero:H.T p=0) (komar:∀v w:TVec p,actualOriginalKillingTensor H p v w=0):
    ∃U:Set M,IsOpen U ∧ p∈U ∧ ∀q∈U,H.T q=0 := by
  classical
  let e:=extChartAt STModel p
  let z:=e p
  have pS:p∈e.source:=mem_extChartAt_source p
  have zT:z∈e.target:=e.map_source pS
  have recover:e.symm z=p:=e.left_inv pS
  obtain ⟨vz,DV⟩:=kn_actual_zero_original_Killing_value_and_zero_Komar_at_the_same_physical_event_pay_the_zero_actual_written_first_jet H p zero komar
  let G:=H.normWrittenOriginalFlow p
  have nG:ContDiffAt ℝ ∞ G (0,z):=H.norm_original_written_flow_smooth p zT
  have aG:G (0,z)=z:=by
    change e (H.flow.eval 0 (e.symm z))=z
    rw [H.flow.zero,recover]
  obtain ⟨A⟩:=actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target
    (isOpen_extChartAt_target p) (fun _ h=>h) z zT
  obtain ⟨B⟩:=A.normalBox_exists
  let U:=e.source ∩ e ⁻¹' ball z B.r
  have uO:IsOpen U:=(continuousOn_extChartAt p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) isOpen_ball
  have zb:z∈ball z B.r:=mem_ball_self B.r_pos
  refine ⟨U,uO,⟨pS,zb⟩,?_⟩
  intro q hq
  let y:=e q
  have qS:q∈e.source:=hq.1
  have yb:y∈ball z B.r:=hq.2
  let v:=B.log z y
  let u:GeodesicState:=(z,v)
  have uA:u∈A.domain:=(B.src z zb v ((B.velocity_small zb yb).trans (half_lt_self B.δ_pos))).2
  have expY:A.exp u=y:=B.log_right zb yb
  let J:=fun t:ℝ=>(G (t,z),fderiv ℝ G (t,z) (0,v))
  have home₀:(fun w:E=>G (0,w))=ᶠ[𝓝 z]id:=by
    filter_upwards [(isOpen_extChartAt_target p).eventually_mem zT] with w hw
    change e (H.flow.eval 0 (e.symm w))=w
    rw [H.flow.zero,e.right_inv hw]
  have col₀:fderiv ℝ G (0,z) (0,v)=v:=by
    rw [←jointChartSpatialDifferential_eq_slice G 0 z v (nG.differentiableAt (by simp)),
      home₀.fderiv_eq]
    exact congrArg (fun L:E→L[ℝ]E=>L v) (hasFDerivAt_id z).fderiv
  have J0:J 0=u:=Prod.ext aG col₀
  have r₁:HasDerivAt (fun t:ℝ=>G (t,z)) (0:E) 0 := by
    have h:=writtenTime_hasDerivAt_actualT H p z zT
    change HasDerivAt (fun t:ℝ=>G (t,z)) (chartForward p (e.symm z) (H.T (e.symm z))) 0 at h
    have column : chartForward p (e.symm z) (H.T (e.symm z)) = (0:E) := by
      rw [recover,zero,map_zero]
    exact column ▸ h
  have r₂:HasDerivAt (fun t:ℝ=>fderiv ℝ G (t,z) (0,v)) (0:E) 0 := by
    have h:=writtenFlowSpatialJacobian_hasDerivAt G z v (nG.of_le (by simp))
    change HasDerivAt _ (fderiv ℝ (writtenGenerator H.flow p) z v) 0 at h
    change fderiv ℝ (writtenGenerator H.flow p) z=0 at DV
    rw [DV,ContinuousLinearMap.zero_apply] at h
    exact h
  have rJ:HasDerivAt J (0:GeodesicState) 0:=r₁.prodMk r₂
  have nearA:∀ᶠ t in 𝓝 (0:ℝ),J t∈A.domain:=by
    have h:J 0∈A.domain:=J0.symm ▸ uA
    exact rJ.continuousAt.eventually (A.domain_open.mem_nhds h)
  have nearP:∀ᶠ t in 𝓝 (0:ℝ),H.flow.eval t p∈e.source:=by
    have c:Continuous (fun t:ℝ=>H.flow.eval t p):=
      H.flow_smooth.continuous.comp (continuous_id.prodMk continuous_const)
    have h:H.flow.eval 0 p∈e.source:=by rw [H.flow.zero];exact pS
    exact c.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds h)
  have nearG:∀ᶠ t in 𝓝 (0:ℝ),DifferentiableAt ℝ G (t,z):=by
    have c:ContinuousAt (fun t:ℝ=>(t,z)) 0:=continuous_id.continuousAt.prodMk continuousAt_const
    have k:ContDiffAt ℝ 1 G ((0:ℝ),z):=nG.of_le (by simp)
    have C:∀ᶠ a in 𝓝 ((0:ℝ),z),ContDiffAt ℝ 1 G a:=k.eventually (by simp)
    exact (c.eventually C).mono fun _ h=>h.differentiableAt (by decide)
  have value : (fun t:ℝ=>e (H.flow.eval t q))=ᶠ[𝓝 0] A.exp∘J := by
    filter_upwards [nearA,nearP,nearG] with t tj tp tg
    have src:(phaseOut p u).1∈e.source:=by change e.symm z∈e.source;rw [recover];exact pS
    have post:(H.stationaryPhase t (phaseOut p u)).1∈e.source:=by
      change H.flow.eval t (e.symm z)∈e.source
      rwa [recover]
    have regis:=H.stationaryPhase_chart t p p src post
    rw [phaseIn_out p (show u.1∈e.target from zT)] at regis
    have same:J t=stateMap (H.stationWrite t p p) u:=by
      apply Prod.ext
      · rfl
      · change fderiv ℝ G (t,z) (0,v)=fderiv ℝ (fun w:E=>G (t,w)) z v
        exact (jointChartSpatialDifferential_eq_slice G t z v tg).symm
    have hInit:phaseOut p (J t)=H.stationaryPhase t (phaseOut p u):=by
      rw [same,regis,phaseOut_in p post]
    have h:=H.actualChartIVP_stationary_exp t p p A A (fun _ h=>h) (fun _ h=>h) uA tj hInit
    rw [expY,e.left_inv qS] at h
    have expT:A.exp (J t)∈e.target:=by
      rw [←A.unitArc_one tj]
      exact (A.unitArc_true tj 1 (right_mem_Icc.mpr (by norm_num))).1
    change e (H.flow.eval t q)=A.exp (J t)
    rw [h,e.right_inv expT]
  have da:DifferentiableAt ℝ A.exp (J 0):=by
    rw [J0]
    exact (A.joint_regular uA).snd.differentiableAt (by decide)
  have ev:HasDerivAt (A.exp∘J) (0:E) 0:=by
    simpa only [map_zero] using da.hasFDerivAt.comp_hasDerivAt 0 rJ
  have trueDeriv:=writtenTime_hasDerivAt_actualT H p y (e.map_source qS)
  change HasDerivAt (fun t:ℝ=>e (H.flow.eval t (e.symm (e q))))
    (chartForward p (e.symm (e q)) (H.T (e.symm (e q)))) 0 at trueDeriv
  rw [e.left_inv qS] at trueDeriv
  have dv:chartForward p q (H.T q)=0:=trueDeriv.unique (ev.congr_of_eventuallyEq value)
  have hv:=congrArg (chartBackward p q) dv
  rwa [chartBackward_forward p q qS,map_zero] at hv

end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_zero_original_Killing_value_and_zero_Komar_at_the_same_physical_event_pay_the_zero_actual_written_first_jet
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_Killing_zero_one_jet_at_one_event_gives_zero_on_a_genuine_open_normal_room
