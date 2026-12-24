import TOD2_CORNER_GNC_ACTUAL_SAME_EXP_RADIAL_STAYS_OPEN_R4
import TOD2_CORNER_ACTUAL_CANONICAL_TRANSVERSE_EXP_FROM_ONLY_POSITIVE_IMMERSION_M17
import TOD6_HORIZON_GENERATOR_ACTUAL_ORIGINAL_AFFINE_SPRAY_SMOOTH_R2

/-! C30R, §5, lines 2320–2335. The radius is the whole ray from the
abstract axis, with BOTH normal coordinates scaled. No cone condition on
their ratio, uniform regularity of an absent physical vertex, or original
group action outside the positive quadrant is assumed. On the material
overlap only, the second theorem reads the same true flight in spacetime. -/
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge GeodesicPath ClassificationInput
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

def actualCornerTwoNormalPart : E →L[ℝ] E :=
  (axisRead 0).smulRight (eAxis 0) + (axisRead 1).smulRight (eAxis 1)
def actualCornerFootPart : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - actualCornerTwoNormalPart

private theorem normalParts (x:E) :
    axisRead 0 (actualCornerTwoNormalPart x)=axisRead 0 x ∧
    axisRead 1 (actualCornerTwoNormalPart x)=axisRead 1 x ∧
    axisRead 0 (actualCornerFootPart x)=0 ∧ axisRead 1 (actualCornerFootPart x)=0 := by
  have N : actualCornerTwoNormalPart x = (axisRead 0 x) • eAxis 0 + (axisRead 1 x) • eAxis 1 := rfl
  have n0:axisRead 0 (actualCornerTwoNormalPart x)=axisRead 0 x := by
    rw [N,map_add,map_smul,map_smul];simp [axisRead,eAxis]
  have n1:axisRead 1 (actualCornerTwoNormalPart x)=axisRead 1 x := by
    rw [N,map_add,map_smul,map_smul];simp [axisRead,eAxis]
  refine ⟨n0,n1,?_,?_⟩
  · change axisRead 0 (x-actualCornerTwoNormalPart x)=0
    rw [map_sub,n0,sub_self]
  · change axisRead 1 (x-actualCornerTwoNormalPart x)=0
    rw [map_sub,n1,sub_self]

private theorem normalHomothety (x:E) (t:ℝ) :
    let b:=actualCornerFootPart;let n:=actualCornerTwoNormalPart
    let y:=b x+t • n x
    b y=b x ∧ n y=t • n x ∧
    axisRead 0 y=t*axisRead 0 x ∧ axisRead 1 y=t*axisRead 1 x := by
  intro b n y
  obtain ⟨n0,n1,b0,b1⟩:=normalParts x
  have fix : n (n x)=n x := by
    change (axisRead 0 (n x)) • eAxis 0+(axisRead 1 (n x)) • eAxis 1=
      (axisRead 0 x) • eAxis 0+(axisRead 1 x) • eAxis 1
    rw [n0,n1]
  have kill:n (b x)=0:=by
    change n (x-n x)=0
    rw [map_sub,fix,sub_self]
  have ny:n y=t • n x:=by dsimp only [y];rw [map_add,map_smul,kill,fix,zero_add]
  refine ⟨?_,ny,?_,?_⟩
  · change y-n y=b x
    rw [ny];exact add_sub_cancel_right _ _
  · dsimp only [y];rw [map_add,map_smul,b0,n0,zero_add,smul_eq_mul]
  · dsimp only [y];rw [map_add,map_smul,b1,n1,zero_add,smul_eq_mul]

private theorem entireRadiusNear {p:E} (N:actualCornerTwoNormalPart p=0)
    (B:actualCornerFootPart p=p) {V:Set E} (Vn:V∈𝓝 p):
    ∀ᶠ x in 𝓝 p,∀ t∈Icc (0:ℝ) 1,actualCornerFootPart x+t • actualCornerTwoNormalPart x∈V := by
  obtain ⟨ε,ep,h⟩:=Metric.mem_nhds_iff.mp Vn
  have bn:∀ᶠ x in 𝓝 p,actualCornerFootPart x∈ball p (ε/2):=
    actualCornerFootPart.continuous.continuousAt.eventually (B.symm ▸ ball_mem_nhds p (half_pos ep))
  have nn:∀ᶠ x in 𝓝 p,actualCornerTwoNormalPart x∈ball 0 (ε/2):=
    actualCornerTwoNormalPart.continuous.continuousAt.eventually (N.symm ▸ ball_mem_nhds 0 (half_pos ep))
  filter_upwards [bn,nn] with x bx nx
  intro t ht
  apply h
  rw [mem_ball,dist_eq_norm] at bx ⊢
  rw [mem_ball,dist_zero_right] at nx
  have tn:‖t‖≤1:=by simpa only [Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2
  calc
    _=‖(actualCornerFootPart x-p)+t • actualCornerTwoNormalPart x‖:=by rw [sub_add_eq_add_sub]
    _≤_:=norm_add_le _ _
    _<ε:=by
      rw [norm_smul]
      have hp:=mul_le_mul_of_nonneg_right tn (norm_nonneg (actualCornerTwoNormalPart x))
      linarith only [bx,nx,hp]

/-- The positive/closed faces and every point of the radial geodesic,
uniformly in both normal components. The actual IVP comes from the
smooth spray of this very completed Gaussian metric, not another metric. -/
theorem the_actual_normal_exponential_keeps_both_full_quadrants_and_the_entire_positive_radius_of_the_same_true_geodesic
    (κ P:ℝ)(f:E→ℝ)(h:Fin 2→E→ℝ)(γ:Fin 2→Fin 2→E→ℝ)
    (O:Set E)(op:IsOpen O)(p:E)(po:p∈O)(pa:axisRead 0 p=0)(pb:axisRead 1 p=0)
    (F:∀y∈O,DifferentiableAt ℝ (gncActualCompletedCornerCoefficient κ P f) y)
    (H:∀j,∀y∈O,DifferentiableAt ℝ (gncActualCompletedCornerCoefficient κ P (h j)) y)
    (spray:ContDiffOn ℝ ∞ (geodesicField (gncActualCompletedMetricMatrix κ P f h γ))
      ((Prod.fst:GeodesicState→E) ⁻¹' O)) :
    let G:=gncActualCompletedMetricMatrix κ P f h γ
    let b:=actualCornerFootPart;let n:=actualCornerTwoNormalPart
    ∃A:ActualChartIVP G O p,∃e:OpenPartialHomeomorph E E,
      (∀ x,e x=A.exp (b x,n x)) ∧ e p=p ∧ p∈e.source ∧ p∈e.target ∧
      ContDiffAt ℝ ∞ e.symm p ∧
      ∀ᶠ x in 𝓝 p, (b x,n x)∈A.domain ∧ b x∈O ∧
        ((0<axisRead 0 (e x)∧0<axisRead 1 (e x))↔(0<axisRead 0 x∧0<axisRead 1 x)) ∧
        ((0≤axisRead 0 (e x)∧0≤axisRead 1 (e x))↔(0≤axisRead 0 x∧0≤axisRead 1 x)) ∧
        (0<axisRead 0 x→0<axisRead 1 x→∀t∈Ioc (0:ℝ) 1,
          (A.unitArc (b x,n x) t).1∈O ∧ 0<axisRead 0 (A.unitArc (b x,n x) t).1 ∧
            0<axisRead 1 (A.unitArc (b x,n x) t).1) := by
  intro G b n
  have reg:RegularSpray G O:=fun _ hx=>
    (spray.contDiffAt ((op.preimage continuous_fst).mem_nhds hx)).of_le (by simp)
  obtain ⟨A,smooth⟩:=actualChartIVP_smooth_for_original_affine_metric G O op p po spray
  let U:E→L[ℝ]GeodesicState:=b.prod n
  let Φ:=fun x:E=>A.exp (U x)
  have np:n p=0:=by change (axisRead 0 p) • eAxis 0+(axisRead 1 p) • eAxis 1=0;rw [pa,pb,zero_smul,zero_smul,zero_add]
  have bp:b p=p:=by change p-n p=p;rw [np,sub_zero]
  have up:U p=(p,0):=Prod.ext bp np
  let V := U ⁻¹' A.domain
  have ov:IsOpen V:=A.domain_open.preimage U.continuous
  have pv:p∈V:=by change U p∈A.domain;rw [up];exact A.domain_mem
  have pp:Φ p=p:=by change A.exp (U p)=p;rw [up];exact congrArg Prod.snd A.joint_rest
  have phi:ContDiffOn ℝ ∞ Φ V:=fun x hx=>
    ((A.actual_exp_contDiffAt_infty smooth hx).comp x U.contDiff.contDiffAt).contDiffWithinAt
  have hd:HasFDerivAt Φ (ContinuousLinearMap.id ℝ E) p:=by
    have dc:HasFDerivAt A.exp ((ContinuousLinearMap.fst ℝ E E)+(ContinuousLinearMap.snd ℝ E E)) (U p):=up.symm ▸ A.exp_deriv_rest
    have da:=dc.comp p ((show HasFDerivAt U U p from U.hasFDerivAt))
    have eq:((ContinuousLinearMap.fst ℝ E E)+(ContinuousLinearMap.snd ℝ E E)).comp U=ContinuousLinearMap.id ℝ E:=by
      ext w : 1
      change (w-n w)+n w=w
      exact sub_add_cancel _ _
    rw [eq] at da
    exact da
  let E₀:=ContinuousLinearEquiv.refl ℝ E
  have hd':HasFDerivAt Φ E₀.toContinuousLinearMap p:=hd
  have hp:ContDiffAt ℝ ∞ Φ p:=phi.contDiffAt (ov.mem_nhds pv)
  let e:=hp.toOpenPartialHomeomorph Φ hd' (by simp)
  have ax:∀ᶠ x in 𝓝 p,(axisRead 0 x=0→axisRead 0 (Φ x)=0)∧(axisRead 1 x=0→axisRead 1 (Φ x)=0):=by
    filter_upwards [ov.mem_nhds pv,entireRadiusNear np bp (op.mem_nhds po)] with x dom radius
    obtain ⟨_,_,b0,b1⟩:=normalParts x
    constructor
    · intro ax0
      have w:n x=axisRead 1 x • eAxis 1:=by change axisRead 0 x • eAxis 0+axisRead 1 x • eAxis 1=_;rw [ax0,zero_smul,zero_add]
      have z:=gnc_actual_same_completed_exp_reads_transverse_axis κ P f h γ A reg (b x) (axisRead 1 x)
        (by simpa only [←w] using (show (b x,n x)∈A.domain from dom))
        (fun t ht=>by simpa only [←w] using radius t ht)
      change axisRead 0 (A.exp (b x,n x))=0
      rw [w,z,map_add,map_smul,b0];simp [axisRead,eAxis]
    · intro ax1
      have w:n x=axisRead 0 x • eAxis 0:=by change axisRead 0 x • eAxis 0+axisRead 1 x • eAxis 1=_;rw [ax1,zero_smul,add_zero]
      let c:=fun t:ℝ=>(b x+t • ((axisRead 0 x) • eAxis 0),(axisRead 0 x) • eAxis 0)
      have z:=gnc_actual_corner_metric_A_axis_ray_same_true_spray κ P f h γ (b x) (axisRead 0 x) O b1
        (fun t ht=>by simpa only [←w] using radius t ht) F H
      have eq:=actual_short_exponential_reads_any_same_physical_unit_arc A reg (b x,(axisRead 0 x) • eAxis 0)
        (by simpa only [←w] using (show (b x,n x)∈A.domain from dom)) c z.1 (by simp [c])
      change axisRead 1 (A.exp (b x,n x))=0
      rw [w,eq]
      change axisRead 1 (b x+(1:ℝ) • ((axisRead 0 x) • eAxis 0))=0
      rw [one_smul,map_add,map_smul,b1];simp [axisRead,eAxis]
  have pos(j:Ix4):0<axisRead j (fderiv ℝ Φ p (eAxis j)):=by rw [hd.fderiv];simp [axisRead,eAxis]
  have q0:=gnc_actual_axis_sign_germ_from_true_axis_eq Φ V ov p pv phi 0 pa (ax.mono fun x h=>h.1) (pos 0)
  have q1:=gnc_actual_axis_sign_germ_from_true_axis_eq Φ V ov p pv phi 1 pb (ax.mono fun x h=>h.2) (pos 1)
  let Q:Set E:={z|0<axisRead 0 z∧0<axisRead 1 z}
  have interiorPart:{x:E|U x∈A.domain∧(x∈Q→Φ x∈Q)}∈𝓝 p:=by
    filter_upwards [ov.mem_nhds pv,q0,q1] with x v h0 h1
    exact ⟨v,fun h=>⟨h0.2.1.mpr h.1,h1.2.1.mpr h.2⟩⟩
  refine ⟨A,e,fun _=>rfl,pp,hp.mem_toOpenPartialHomeomorph_source hd' (by simp),?_,?_,?_⟩
  · rw [←pp];exact hp.image_mem_toOpenPartialHomeomorph_target hd' (by simp)
  · rw [←pp];exact hp.to_localInverse hd' (by simp)
  · have bo:∀ᶠ x in 𝓝 p,b x∈O:=b.continuous.continuousAt.eventually (bp.symm ▸ op.mem_nhds po)
    filter_upwards [ov.mem_nhds pv,bo,q0,q1,entireRadiusNear np bp interiorPart] with x dom room s0 s1 all
    refine ⟨dom,room,and_congr s0.2.1 s1.2.1,and_congr s0.2.2 s1.2.2,?_⟩
    intro h0 h1 t ht
    have t0:=ht.1.le
    have hscale:=normalHomothety x t
    let y:=b x+t • n x
    have uy:U y=geodesicStateScale t (U x):=Prod.ext hscale.1 hscale.2.1
    have hy:=all t ⟨t0,ht.2⟩
    have yp:y∈Q:=⟨hscale.2.2.1.symm ▸ mul_pos ht.1 h0,hscale.2.2.2.symm ▸ mul_pos ht.1 h1⟩
    have hrad:=A.exp_radial_eq_true_unitArc reg dom ⟨(by norm_num:(-1:ℝ)≤0).trans t0,ht.2⟩ (uy ▸ hy.1)
    have exactAt:Φ y=(A.unitArc (U x) t).1:=by change A.exp (U y)=_;rw [uy];exact hrad
    have openSide:(A.unitArc (U x) t).1∈Q:=exactAt ▸ hy.2 yp
    exact ⟨(A.unitArc_true dom t ⟨(by norm_num:(-1:ℝ)≤0).trans t0,ht.2⟩).1,openSide⟩

/-- On an *attained* corner the immersion is an actual original chart at
the foot. It need only preserve the metric on the positive open side. -/
theorem the_material_overlap_reads_the_same_simultaneous_normal_flight_in_the_original_spacetime_on_the_full_positive_quadrant
    {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    (L:ClassificationInput (M:=M) (S:=S)) (i:E→M)
    (κ P:ℝ)(f:E→ℝ)(h:Fin 2→E→ℝ)(γ:Fin 2→Fin 2→E→ℝ)
    (O:Set E)(op:IsOpen O)(p:E)(po:p∈O)(pa:axisRead 0 p=0)(pb:axisRead 1 p=0)
    (F:∀y∈O,DifferentiableAt ℝ (gncActualCompletedCornerCoefficient κ P f) y)
    (H:∀j,∀y∈O,DifferentiableAt ℝ (gncActualCompletedCornerCoefficient κ P (h j)) y)
    (sm:ContMDiffOn STModel STModel ∞ i O) :
    let G:=gncActualCompletedMetricMatrix κ P f h γ
    let Q:=O∩{z:E|0<axisRead 0 z∧0<axisRead 1 z}
    (∀a b:Ix4,ContDiffOn ℝ ∞ (fun z=>G z a b) O) →
    (∀z∈O,(G z).det<0) → (∀z a b,G z a b=G z b a) →
    (∀z∈Q,∀v w:E,L.g (i z) (mfderiv STModel STModel i z v) (mfderiv STModel STModel i z w)=chartB G z v w) →
    ∃A:ActualChartIVP G O p,∃e:OpenPartialHomeomorph E E,
      (∀x,e x=A.exp (actualCornerFootPart x,actualCornerTwoNormalPart x)) ∧ e p=p ∧ p∈e.source ∧ p∈e.target ∧
      ContDiffAt ℝ ∞ e.symm p ∧ ∀ᶠ x in 𝓝 p,
        0<axisRead 0 x→0<axisRead 1 x→
          (0<axisRead 0 (e x) ∧ 0<axisRead 1 (e x)) ∧
          L.actualExpBase (i (actualCornerFootPart x),mfderiv STModel STModel i (actualCornerFootPart x) (actualCornerTwoNormalPart x))=i (e x) := by
  intro G Q smoothG detG symG pair
  have invert (z:E)(hz:z∈O):(G z).det≠0:=(detG z hz).ne
  have spray:=horizon_written_spray_contDiffOn G op smoothG invert
  have conn (z:E)(hz:z∈O):MetricConnectionAt G z∧MetricJetAt G z:=
    horizon_written_metricConnectionAt_of_smooth_coefficients G op smoothG invert symG hz
  have con:(∀z∈O,MetricConnectionAt G z):=fun z hz=>(conn z hz).1
  have reg:RegularWrittenMetric G O:=fun z hz=>⟨(conn z hz).2,invert z hz,(con z hz).symm⟩
  obtain ⟨A,e,eq,ep,src,tgt,inv,near⟩:=
    the_actual_normal_exponential_keeps_both_full_quadrants_and_the_entire_positive_radius_of_the_same_true_geodesic κ P f h γ O op p po pa pb F H spray
  refine ⟨A,e,eq,ep,src,tgt,inv,?_⟩
  have qo:IsOpen Q:=op.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
  filter_upwards [near] with x hx
  intro a b
  refine ⟨hx.2.2.1.mpr ⟨a,b⟩,?_⟩
  rw [eq]
  exact gnc_actual_true_positive_immersion_identifies_the_canonical_physical_transverse_endpoint
    L G O Q op qo (fun _ h=>h.1) i sm con reg pair A hx.1 hx.2.1 (hx.2.2.2.2 a b)
/-- If the common vertex is omitted in spacetime there is no physical
event at which to invoke uniqueness. Instead compare the two genuinely
completed coordinate metrics. Equality of their pullback is needed only
on their shared OPEN positive quadrant. The derivative of the transition
at the vertex, and not an arbitrary extension of the physical field off
that quadrant, transports the initial normal velocity. -/
theorem two_actual_completed_corner_rooms_intertwine_their_entire_joint_normal_exponentials_from_only_the_open_wedge_isometry
    (G F:Cov2)(O V Q:Set E)(oo:IsOpen O)(vo:IsOpen V)(qo:IsOpen Q)(sub:Q⊆O)
    (φ:E→E)(maps:MapsTo φ O V)(smooth:ContDiffOn ℝ ∞ φ O)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)(gn:∀z∈O,(G z).det<0)
    (gy:∀z i j,G z i j=G z j i)
    (fs:∀i j,ContDiffOn ℝ ∞ (fun z=>F z i j) V)(fn:∀z∈V,(F z).det<0)
    (fy:∀z i j,F z i j=F z j i)
    (iso:∀z∈Q,∀u v:E,immersionMetric F φ z u v=chartB G z u v)
    {p q:E}(A:ActualChartIVP G O p)(B:ActualChartIVP F V q)
    (u:GeodesicState)(src:u∈A.domain)(dst:stateMap φ u∈B.domain)
    (side:∀t∈Ioc (0:ℝ) 1,(A.unitArc u t).1∈Q):
    φ (A.exp u)=B.exp (stateMap φ u):=by
  have Gd(z:E)(hz:z∈O):(G z).det≠0:=(gn z hz).ne
  have Fd(z:E)(hz:z∈V):(F z).det≠0:=(fn z hz).ne
  have gc(z:E)(hz:z∈O):MetricConnectionAt G z∧MetricJetAt G z:=
    horizon_written_metricConnectionAt_of_smooth_coefficients G oo gs Gd gy hz
  have fc(z:E)(hz:z∈V):MetricConnectionAt F z∧MetricJetAt F z:=
    horizon_written_metricConnectionAt_of_smooth_coefficients F vo fs Fd fy hz
  have reg:RegularWrittenMetric G O:=fun z hz=>⟨(gc z hz).2,Gd z hz,(gc z hz).1.symm⟩
  have onto(z:E)(hz:z∈Q):Surjective (fderiv ℝ φ z):=by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=(fderiv ℝ φ z).toLinearMap) rfl).mp
    intro v w eq
    apply gnc_actual_nondegenerate_written_metric_detects_same_right_vector G z (Gd z (sub hz))
    intro h
    rw [←iso z hz h v,←iso z hz h w]
    exact congrArg (fun k:E=>chartB F (φ z) (fderiv ℝ φ z h) k) eq
  have con(z:E)(hz:z∈O)(hq:z∈closure Q):ConnectionMap G F φ z:=
    gnc_actual_connection_closed_side_from_same_open_metric oo qo sub smooth
      (fun t ht=>(gc t ht).1) (fun t ht=>(fc (φ t) (maps ht)).1) reg
      (fun t ht=>⟨(fc (φ t) (maps ht)).2,Fd (φ t) (maps ht)⟩) onto
      (fun t ht=>gnc_actual_nondegenerate_written_metric_detects_same_right_vector F (φ t) (Fd _ (maps (sub ht)))) iso hz hq
  have fspray:=horizon_written_spray_contDiffOn F vo fs Fd
  have regF:RegularSpray F V:=fun _ hz=>(fspray.contDiffAt ((vo.preimage continuous_fst).mem_nhds hz)).of_le (by simp)
  let c:=stateMap φ∘A.unitArc u
  have zc:(A.unitArc u 0).1∈closure Q:=by
    have z:(0:ℝ)∈closure (Ioc (0:ℝ) 1):=by rw [closure_Ioc zero_ne_one];exact ⟨le_rfl,zero_le_one⟩
    letI : NeBot (𝓝[Ioc (0:ℝ) 1] (0:ℝ)):=mem_closure_iff_nhdsWithin_neBot.mp z
    have d:ContinuousAt (fun t=>(A.unitArc u t).1) 0:=
      (A.unitArc_true src 0 ⟨by norm_num,zero_le_one⟩).2.continuousAt.fst
    have lim:Tendsto (fun t:ℝ=>(A.unitArc u t).1) (𝓝[Ioc (0:ℝ) 1] (0:ℝ)) (𝓝 (A.unitArc u 0).1):=d.continuousWithinAt
    have ev:∀ᶠ t in 𝓝[Ioc (0:ℝ) 1] (0:ℝ),(A.unitArc u t).1∈Q:=by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact side t ht
    exact mem_closure_of_tendsto lim ev
  have arc:TrueGeodesicArc F V c (Icc (0:ℝ) 1):=by
    intro t ht
    obtain ⟨zo,der⟩:=A.unitArc_true src t ⟨(by norm_num:(-1:ℝ)≤0).trans ht.1,ht.2⟩
    have cl:(A.unitArc u t).1∈closure Q:=by
      rcases eq_or_lt_of_le ht.1 with zero|pos
      · simpa only [←zero] using zc
      · exact subset_closure (side t ⟨pos,ht.2⟩)
    have sφ:ContDiffAt ℝ (1+1) φ (A.unitArc u t).1:=(smooth.contDiffAt (oo.mem_nhds zo)).of_le (by simp)
    have d:=stateMap_jet sφ der rfl
    rw [ConnectionMap.spray (con _ zo cl)] at d
    exact ⟨maps zo,d⟩
  have start:c 0=stateMap φ u:=congrArg (stateMap φ) (A.unitArc_zero u)
  have terminal:=actual_short_exponential_reads_any_same_physical_unit_arc B regF (stateMap φ u) dst c arc start
  change B.exp (stateMap φ u)=φ ((A.unitArc u 1).1) at terminal
  rw [A.unitArc_one src] at terminal
  exact terminal.symm

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_material_overlap_reads_the_same_simultaneous_normal_flight_in_the_original_spacetime_on_the_full_positive_quadrant

#print axioms EMClassification.C30RSeatEnds.two_actual_completed_corner_rooms_intertwine_their_entire_joint_normal_exponentials_from_only_the_open_wedge_isometry
