import C30RSeatEndsTheLocalNormalExponentialWritersOnOneActualPhysicalArmFormOneOriginalPositiveQuadrantAtlasAtEveryPairOfAngularLabelsOfItsSingleGlobalMaterialGaussianR4
import C30RSeatEndsTrueFlightHasSmoothOpenInverse
open Set Filter Function Metric Topology
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge GeodesicPath ClassificationInput
noncomputable section
local notation "E" => SpaceTimeModel
private theorem whole_end_axis_of_this_same_IVP
    (κ T:ℝ)(G:Cov2)(O:Set E)(oo:IsOpen O)(p:E)(po:p∈O)(p0:axisRead 0 p=0)(p1:axisRead 1 p=0)
    (form:ActualRegisteredNormalFormOfTheCompletedArm κ T G O)(reg:RegularSpray G O)
    (A:ActualChartIVP G O p)(e:OpenPartialHomeomorph E E)
    (exactFlight:∀x,e x=A.exp (actualCornerFootPart x,actualCornerTwoNormalPart x)):
    ∀ᶠ x:E in 𝓝 p,(axisRead 0 x=0 ∨ axisRead 1 x=0)→e x=x:=by
  obtain ⟨f,h,γ,eq,fs,hs,_⟩:=form
  subst G
  let b:=actualCornerFootPart;let n:=actualCornerTwoNormalPart
  have np:n p=0:=by change (axisRead 0 p) • eAxis 0+(axisRead 1 p) • eAxis 1=0;rw [p0,p1,zero_smul,zero_smul,zero_add]
  have bp:b p=p:=by change p-n p=p;rw [np,sub_zero]
  have at0:(b p,n p)=(p,0):=Prod.ext bp np
  have dom:∀ᶠ x:E in 𝓝 p,(b x,n x)∈A.domain:=(b.continuous.prodMk n.continuous).continuousAt (at0.symm ▸ A.domain_open.mem_nhds A.domain_mem)
  obtain ⟨ε,ep,ballO⟩:=Metric.mem_nhds_iff.mp (oo.mem_nhds po)
  have bn:∀ᶠ x in 𝓝 p,b x∈ball p (ε/2):=b.continuous.continuousAt.eventually (bp.symm ▸ ball_mem_nhds p (half_pos ep))
  have nn:∀ᶠ x in 𝓝 p,n x∈ball 0 (ε/2):=n.continuous.continuousAt.eventually (np.symm ▸ ball_mem_nhds 0 (half_pos ep))
  filter_upwards [bn,nn,dom] with x bx nx dx
  have radius(t:ℝ)(ht:t∈Icc (0:ℝ) 1):b x+t • n x∈O:=by
    apply ballO
    rw [mem_ball,dist_eq_norm] at bx ⊢
    rw [mem_ball,dist_zero_right] at nx
    have tn:‖t‖≤1:=by simpa only [Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2
    calc
      _=‖(b x-p)+t • n x‖:=by rw [sub_add_eq_add_sub]
      _≤_:=norm_add_le _ _
      _<ε:=by rw [norm_smul];have h:=mul_le_mul_of_nonneg_right tn (norm_nonneg (n x));linarith only [bx,nx,h]
  have b1:axisRead 1 (b x)=0:=by
    change axisRead 1 (x-((axisRead 0 x) • eAxis 0+(axisRead 1 x) • eAxis 1))=0
    rw [map_sub,map_add,map_smul,map_smul];simp [axisRead,eAxis]
  rintro (az|bz)
  · have w:n x=axisRead 1 x • eAxis 1:=by change axisRead 0 x • eAxis 0+axisRead 1 x • eAxis 1=_;rw [az,zero_smul,zero_add]
    have z:=gnc_actual_same_completed_exp_reads_transverse_axis κ T f h γ A reg (b x) (axisRead 1 x)
        (by simpa only [←w] using dx) (fun t ht=>by simpa only [←w] using radius t ht)
    calc
      e x=A.exp (b x,n x):=exactFlight x
      _=b x+n x:=by rw [w,z]
      _=x:=sub_add_cancel _ _
  · have w:n x=axisRead 0 x • eAxis 0:=by change axisRead 0 x • eAxis 0+axisRead 1 x • eAxis 1=_;rw [bz,zero_smul,add_zero]
    let c:=fun t:ℝ=>(b x+t • ((axisRead 0 x) • eAxis 0),(axisRead 0 x) • eAxis 0)
    have z:=gnc_actual_corner_metric_A_axis_ray_same_true_spray κ T f h γ (b x) (axisRead 0 x) O b1
      (fun t ht=>by simpa only [←w] using radius t ht)
      (fun z hz=>(fs.contDiffAt (oo.mem_nhds hz)).differentiableAt (by simp))
      (fun k z hz=>((hs k).contDiffAt (oo.mem_nhds hz)).differentiableAt (by simp))
    have eq:=actual_short_exponential_reads_any_same_physical_unit_arc A reg (b x,(axisRead 0 x) • eAxis 0)
        (by simpa only [←w] using dx) c z.1 (by simp [c])
    calc
      e x=A.exp (b x,n x):=exactFlight x
      _=b x+n x:=by rw [w,eq];change b x+(1:ℝ) • _=_;rw [one_smul]
      _=x:=sub_add_cancel _ _

/-- Unlike an arbitrary homeomorphism preserving the quadrant, the *same*
selected physical normal exponential fixes the affine value and the full
original angular point on either axis, and is a smooth inverse on an
open room that includes both signed sides. This remains true if the
vertex is absent from the physical spacetime. -/
theorem the_fixed_joint_normal_exponential_of_the_chosen_periodic_arm_is_a_genuine_smooth_chart_and_is_pointwise_the_identity_on_both_signed_axes_including_their_angular_coordinates
    {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)(D:ActualNativeGaussianFermiWriter H J κ T i):
    let p:=nativeArmOriginalCenter i
    ∃U:Set E,IsOpen U ∧ p∈U ∧ U⊆(D.U:Set E) ∧
      ∀x∈U,ContDiffAt ℝ ∞ D.e x ∧ ContDiffAt ℝ ∞ D.e.symm (D.e x) ∧
             ((axisRead 0 x=0∨axisRead 1 x=0)→D.e x=x):=by
  intro p
  have p0:axisRead 0 p=0:=by simp [p,nativeArmOriginalCenter,axisRead,eAxis]
  have p1:axisRead 1 p=0:=by simp [p,nativeArmOriginalCenter,axisRead,eAxis]
  have spray:=horizon_written_spray_contDiffOn D.G D.O.isOpen (fun j k=>(D.differentiable j k).1) (fun y hy=>(D.negative y hy).ne)
  have reg:RegularSpray D.G D.O:=fun x hx=>(spray.contDiffAt ((D.O.isOpen.preimage continuous_fst).mem_nhds hx)).of_le (by simp)
  have axes:=whole_end_axis_of_this_same_IVP κ T D.G D.O D.O.isOpen p D.center p0 p1 D.form reg D.A D.e D.exactFlight
  let b:=actualCornerFootPart;let n:=actualCornerTwoNormalPart
  have np:n p=0:=by change (axisRead 0 p) • eAxis 0+(axisRead 1 p) • eAxis 1=0;rw [p0,p1,zero_smul,zero_smul,zero_add]
  have bp:b p=p:=by change p-n p=p;rw [np,sub_zero]
  let Z:E→L[ℝ]GeodesicState:=b.prod n
  have zp:Z p=(p,0):=Prod.ext bp np
  have dE:HasFDerivAt (fun x=>D.A.exp (Z x)) (ContinuousLinearMap.id ℝ E) p:=by
    have dc:HasFDerivAt D.A.exp ((ContinuousLinearMap.fst ℝ E E)+(ContinuousLinearMap.snd ℝ E E)) (Z p):=zp.symm ▸ D.A.exp_deriv_rest
    have h:=dc.comp p (show HasFDerivAt Z Z p from Z.hasFDerivAt)
    have eq:((ContinuousLinearMap.fst ℝ E E)+(ContinuousLinearMap.snd ℝ E E)).comp Z=ContinuousLinearMap.id ℝ E:=by
      ext w : 1;change (w-n w)+n w=w;exact sub_add_cancel _ _
    rw [eq] at h;exact h
  have eq:(fun x=>D.A.exp (Z x))=D.e:=funext (fun z=>(D.exactFlight z).symm)
  rw [eq] at dE
  have src:=D.source D.zero
  have sm:∀ᶠ z:E in 𝓝 p,ContDiffAt ℝ ∞ D.e z:=by filter_upwards [D.U.isOpen.mem_nhds D.zero] with z h;exact D.regular.contDiffAt (D.U.isOpen.mem_nhds h)
  have dI:HasFDerivAt D.e (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap p:=dE
  have back:ContDiffAt ℝ ∞ D.e.symm (D.e p):=D.e.contDiffAt_symm (D.e.map_source src)
        (by rw [D.e.left_inv src];exact dI) (by rw [D.e.left_inv src];exact sm.self_of_nhds)
  obtain ⟨U,uo,up,_,_,native⟩:=a_truly_smooth_physical_flight_on_one_open_room_and_its_actual_zero_inverse_jet_give_a_single_two_sided_smooth_room_with_its_nonsingular_derivative_at_every_point D.e D.e p src Filter.EventuallyEq.rfl sm back
  obtain ⟨V,hv,vo,vp⟩:=_root_.mem_nhds_iff.mp axes
  refine ⟨U∩V∩D.U,(uo.inter vo).inter D.U.isOpen,⟨⟨up,vp⟩,D.zero⟩,fun _ h=>h.2,?_⟩
  intro x hx
  exact ⟨(native x hx.1.1).1,(native x hx.1.1).2.1,hv hx.1.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_fixed_joint_normal_exponential_of_the_chosen_periodic_arm_is_a_genuine_smooth_chart_and_is_pointwise_the_identity_on_both_signed_axes_including_their_angular_coordinates
