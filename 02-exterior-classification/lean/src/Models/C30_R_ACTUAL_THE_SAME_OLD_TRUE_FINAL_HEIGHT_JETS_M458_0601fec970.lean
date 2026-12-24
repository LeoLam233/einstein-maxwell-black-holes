import TOD2_C30R_ACTUAL_ONE_FIXED_TRUE_OLD_PHYSICAL_REFERENCE_PRODUCES_ALL_REGULAR_KILLING_AND_UNDIVIDED_QUOTIENT_ROWS_BEFORE_ANY_FINAL_HEIGHT_M457
import TOD2_C30R_ACTUAL_THE_WHOLE_ZERO_ANGULAR_GRAM_OF_ONE_SMOOTH_OLD_REFERENCE_ROOM_PAYS_THE_LOCAL_STATIC_DEVELOPING_DIAMETER_M456
import TOD2_C30R_ACTUAL_THE_SAME_OLD_STATIONARY_REFERENCE_PAYS_REAL_STATIC_DEVELOPING_SPEEDS_AND_VANISHING_LAPSE_FROM_ITS_OWN_REGULAR_TENSOR_ROWS_M453

/-! A true smooth old reference room through the original face supplies
all the prices needed for a static end to collapse under the developing
map. Use its actual old metric, the derivative of the true Killing flow,
and the original exponential's angular/radial derivatives. The local
speed and lapse are measured on those same physical points. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function Tod4 RestHarmonic SpinClifford PairedGeometry MPCenters ConverseGlue StationaryRotation ChartCovariance
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16500000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
local notation "V" => ℝ×ℝ
local notation "X" => ℝ×(ℝ×ℝ)

theorem kn_actual_the_same_true_old_reference_pays_bounded_development_radial_speed_sqrt_radius_angular_diameter_and_the_original_lapse_decay_from_its_own_zero_sheet
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ)
    (F:MetricField M) (inv:∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ C u F z)
    (Y:OrbitSpace H.flow H.outside→SpaceModel)
    (reg:∀q y,y∈(C.chart q).target→ContDiffAt ℝ ∞ (Y∘(C.chart q).symm) y ∧
      (actualNativeSpatialJacobian (Y∘(C.chart q).symm) y).transpose*actualNativeSpatialJacobian (Y∘(C.chart q).symm) y=
        Real.exp (u ((C.chart q).symm y))^2 • C.metric q y)
    (J:X→M) (O:Set X) (op:IsOpen O) (x:V) (x0:((0:ℝ),x)∈O) (p:M)
    (room:∀z∈O,J z∈(extChartAt STModel p).source)
    (js:ContMDiffOn 𝓘(ℝ,X) STModel ∞ J O)
    (entry:∀z∈O,0<z.1→J z∈H.outside) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let T:=fun z=>D.a⁻¹ • H.T (J z)
    let F₀:=fun z=> -(H.g (J z) (T z) (T z))
    let dJ:=fun z=>mfderiv 𝓘(ℝ,X) STModel J z
    let w:=fun (z:X) (v:X)=>H.g (J z) (T z) (dJ z v)
    let G:=fun (z:X) (a b:X)=>F₀ z*H.g (J z) (dJ z a) (dJ z b)+w z a*w z b
    let N:=actualRecoveryOriginalOrbitLapse H u
    let U:=actualRecoveryExtendDOC H (0:SpaceModel) (Y∘H.actualOrbitProjection)∘J
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q) →
    (∀y,((0:ℝ),y)∈O→F₀ (0,y)=0 ∧ ∀a b:V,G (0,y) (0,a) (0,b)=0) →
    ∃ε>0,∃L≥0,∃K≥0,∃A≥0,
      ∀r∈Ioc (0:ℝ) ε,ContDiffAt ℝ ∞ (fun r=>U (r,x)) r ∧ ‖deriv (fun r=>U (r,x)) r‖≤L ∧
        ∀y∈ball x ε,(r,y)∈O ∧ ‖U (r,y)-U (r,x)‖≤K*Real.sqrt r ∧ N (J (r,y))≤A*Real.sqrt r := by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro T F₀ dJ w G N U ss wc face
  let Z:=actualRecoveryExtendDOC H (0:SpaceModel) (Y∘H.actualOrbitProjection)
  let I:=𝓘(ℝ,X)
  let R:V→L[ℝ]X:=(0:V→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ V)
  have price(z:X)(hz:z∈O)(hp:0<z.1):ContDiffAt ℝ ∞ U z ∧
      ∀v:X,‖fderiv ℝ U z v‖^2=G z v v:=by
    let j:H.actualOutsideOpen:=⟨J z,entry z hz hp⟩
    have sm:ContMDiffAt I STModel ∞ J z:=(js z hz).contMDiffAt (op.mem_nhds hz)
    obtain ⟨zs,read⟩:=kn_actual_the_same_native_static_developing_map_measures_the_undivided_original_Killing_quotient_at_every_genuine_spacetime_event
      H D σ C u F inv Y reg j ss (wc _)
    have cv:ContDiffAt ℝ ∞ U z:=contMDiffAt_iff_contDiffAt.mp (zs.comp z sm)
    refine ⟨cv,fun v=>?_⟩
    have e:fderiv ℝ U z v=mfderiv STModel NativeSpaceModel Z (J z) (dJ z v):=by
      have a:=mfderiv_comp_apply z (zs.mdifferentiableAt (by simp)) (sm.mdifferentiableAt (by simp)) v
      rw [mfderiv_eq_fderiv] at a
      exact a
    let a : SpaceModel := mfderiv STModel NativeSpaceModel Z (J z) (dJ z v)
    have readNorm : ‖a‖^2 = ∑i:Ix3,(a i)^2 := EuclideanSpace.real_norm_sq_eq a
    change fderiv ℝ U z v = a at e
    rw [e,readNorm]
    have row := read (dJ z v) (dJ z v)
    change (∑i:Ix3,a.ofLp i*a.ofLp i)=G z v v at row
    change (∑i:Ix3,(a.ofLp i)^2)=G z v v
    simpa only [pow_two] using row
  have smooth:=kn_actual_a_single_true_old_physical_reference_registers_the_smooth_undivided_quotient_and_every_regular_row_in_its_own_joint_radial_angle_coordinates H D.a⁻¹ J O op p room js
  have smoothF:ContDiffOn ℝ 1 F₀ O:=smooth.1
  have smoothG(a b:X):ContDiffOn ℝ 1 (fun z=>G z a b) O:=(smooth.2 a b).2.2
  let m : X → (V→L[ℝ]V→L[ℝ]ℝ) := fun z =>
    let d : X→L[ℝ]SpaceTimeModel := dJ z
    let L : V→L[ℝ]SpaceTimeModel := d.comp R
    let A : SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ := H.g (J z)
    let K : SpaceTimeModel := T z
    let B : V→L[ℝ]ℝ := (A K).comp L
    F₀ z • A.bilinearComp L L + B.smulRight B
  have mr(z:X)(a b:V):m z a b=G z (0,a) (0,b):=rfl
  let p0:V→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ ℝ
  let p1:V→L[ℝ]ℝ:=ContinuousLinearMap.snd ℝ ℝ ℝ
  let e0:V:=(1,0)
  let e1:V:=(0,1)
  let Q:=fun z:X=>m z e0 e0 • p0.smulRight p0+m z e0 e1 • p0.smulRight p1+
       m z e1 e0 • p1.smulRight p0+m z e1 e1 • p1.smulRight p1
  have dec(a:V):a=(p0 a) • e0+(p1 a) • e1:=by ext <;> simp [p0,p1,e0,e1]
  have eq:m=Q:=by
    funext z
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    calc
      m z a b=m z ((p0 a) • e0+(p1 a) • e1) ((p0 b) • e0+(p1 b) • e1):=
        congrArg₂ (fun q w : V => m z q w) (dec a) (dec b)
      _=Q z a b:=by
        simp only [Q,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.smulRight_apply,smul_eq_mul]
        ring
  have mc:ContDiffOn ℝ 1 m O:=by
    have b(a b:V):ContDiffOn ℝ 1 (fun z=>m z a b) O:=by simpa only [mr] using smoothG (0,a) (0,b)
    have scale {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
        {a : X → ℝ} (ha : ContDiffOn ℝ 1 a O) (c : W) :
        ContDiffOn ℝ 1 (fun z => a z • c) O := ha.smul contDiffOn_const
    have term (x y : V) (C : V→L[ℝ]V→L[ℝ]ℝ) : ContDiffOn ℝ 1 (fun z:X => m z x y • C) O :=
      scale (W := V→L[ℝ]V→L[ℝ]ℝ) (b x y) C
    rw [eq]
    exact (((term e0 e0 (p0.smulRight p0)).add (term e0 e1 (p0.smulRight p1))).add
      (term e1 e0 (p1.smulRight p0))).add (term e1 e1 (p1.smulRight p1))
  have zG(y:V)(hy:((0:ℝ),y)∈O):m (0,y)=0:=by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    simpa only [mr,ContinuousLinearMap.zero_apply] using (face y hy).2 a b
  have dv(r:ℝ)(y:V)(hy:(r,y)∈O)(hp:0<r):
      DifferentiableAt ℝ (fun z=>U (r,z)) y ∧ ∀v:V,‖fderiv ℝ (fun z=>U (r,z)) y v‖^2=m (r,y) v v:=by
    let a:=fun z:V=>(r,z)
    have ad:HasFDerivAt a R y:=(hasFDerivAt_const r y).prodMk (hasFDerivAt_id y)
    have h:=price (r,y) hy hp
    have C:=((h.1.differentiableAt (by simp)).hasFDerivAt.comp y ad)
    have eq(v:V):fderiv ℝ (fun z=>U (r,z)) y v=fderiv ℝ U (r,y) (0,v):=by
      change fderiv ℝ (U∘a) y v=_
      rw [C.fderiv]
      rfl
    exact ⟨C.differentiableAt,fun v=>by rw [eq,mr];exact h.2 (0,v)⟩
  obtain ⟨b,bp,K,K0,angles⟩:=
    kn_actual_the_same_old_written_angular_quadratic_form_yields_the_local_static_development_sqrt_radius_diameter_from_its_own_zero_face_and_first_jet
      x O op x0 m mc zG (fun r z=>U (r,z)) dv
  obtain ⟨h,hp,A,A0,lp⟩:=
    kn_actual_a_genuine_smooth_written_zero_row_on_the_whole_old_reference_face_gives_one_uniform_radial_first_order_price_on_a_smaller_room
      x O op x0 F₀ smoothF (fun y hy=>(face y hy).1)
  let a:=fun r:ℝ=>(r,x)
  let g:=fun z:X=>G z (1,0) (1,0)
  let B:=|g (0,x)|+1
  have smg:ContinuousAt (g∘a) (0:ℝ):=by
    have first : ContinuousAt a (0:ℝ) := by unfold a; fun_prop
    have second : ContinuousAt g (a 0) :=
      (smoothG (1,0) (1,0)).continuousOn.continuousAt (op.mem_nhds x0)
    exact second.comp first
  obtain ⟨l,l0,rr⟩:=Metric.mem_nhds_iff.mp
    (smg.abs.eventually (Iio_mem_nhds (lt_add_one _)) : {r:ℝ| |g (r,x)|<B}∈𝓝 0)
  have B0:0≤B:=by dsimp [B];positivity
  let ε:=min (min b h) (min (l/2) (1/(4*(1+A))))
  have ep:0<ε:=lt_min (lt_min bp hp) (lt_min (by positivity) (by positivity))
  have eb:ε≤b:=(min_le_left _ _).trans (min_le_left _ _)
  have eh:ε≤h:=(min_le_left _ _).trans (min_le_right _ _)
  have er:ε≤l/2:=(min_le_right _ _).trans (min_le_left _ _)
  have eA:ε≤1/(4*(1+A)):=(min_le_right _ _).trans (min_le_right _ _)
  have be:∀r∈Ioc (0:ℝ) ε,∀y∈ball x ε,(r,y)∈O ∧ ‖F₀ (r,y)‖≤A*r:=fun r hr y hy=>
    lp r ⟨hr.1.le,hr.2.trans eh⟩ y (ball_subset_ball eh hy)
  refine ⟨ε,ep,Real.sqrt B,Real.sqrt_nonneg B,K,K0,2*Real.sqrt A,by positivity,?_⟩
  intro r hr
  have pr:=price (r,x) (be r hr x (mem_ball_self ep)).1 hr.1
  have ad:HasDerivAt a (1,0) r:=(hasDerivAt_id r).prodMk (hasDerivAt_const r x)
  have as:ContDiffAt ℝ ∞ a r:=by fun_prop
  have pu : ContDiffAt ℝ ∞ U (a r) := pr.1
  have along : ContDiffAt ℝ ∞ (U ∘ a) r := pu.comp r as
  refine ⟨along,?_,?_⟩
  · have Dv:deriv (fun r=>U (r,x)) r=fderiv ℝ U (r,x) (1,0):=
      ((pr.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r ad).deriv
    have u:r∈ball (0:ℝ) l:=by
      rw [mem_ball,dist_zero_right,Real.norm_of_nonneg hr.1.le]
      linarith only [hr.2.trans er,l0]
    rw [Dv]
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [pr.2 _,Real.sq_sqrt B0]
    exact (le_abs_self _).trans (rr u).le
  · intro y hy
    have v:=be r hr y hy
    let z:H.actualOutsideOpen:=⟨J (r,y),entry (r,y) v.1 hr.1⟩
    let n:=Real.exp (u (H.actualOrbitProjection z))
    have nn:N (J (r,y))=n:=actual_recovery_extended_DOC_read_on_its_physical_source H _ _ z
    have n0:0<n:=Real.exp_pos _
    have fr:F₀ (r,y)=mpScale n*n^2:=by
      change -(H.g z.val (D.a⁻¹ • H.T z.val) (D.a⁻¹ • H.T z.val))=_
      rw [(kn_actual_the_original_static_inverse_before_any_development_pays_the_undivided_stationary_quotient_with_no_clock_or_lapse_denominator H D σ C u F inv z ss).1]
      change -(-mpScale n*n^2)=mpScale n*n^2
      ring
    have fA:F₀ (r,y)≤A*r:=(le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using v.2)
    have sA:A*r≤1/4:=by
      have l:(1+A)*r≤1/4:=by
        have f₀:r*(4*(1+A))≤1:=(le_div_iff₀ (by positivity:0<4*(1+A))).mp (hr.2.trans eA)
        have f:(4*(1+A))*r≤1:=by rw [mul_comm];exact f₀
        nlinarith only [f]
      have k:A*r≤(1+A)*r:=mul_le_mul_of_nonneg_right (by linarith) hr.1.le
      exact k.trans l
    have nv:=kn_actual_the_same_original_static_Killing_norm_controls_the_true_positive_lapse_even_though_both_tend_to_zero n (F₀ (r,y)) n0 fr (fA.trans sA)
    have rate:n≤(2*Real.sqrt A)*Real.sqrt r:=by
      have q:=Real.sqrt_le_sqrt fA
      have b:2*Real.sqrt (A*r)=(2*Real.sqrt A)*Real.sqrt r:=by rw [Real.sqrt_mul A0];ring
      exact nv.trans ((mul_le_mul_of_nonneg_left q (by norm_num)).trans_eq b)
    rw [nn]
    exact ⟨v.1,angles r ⟨hr.1,hr.2.trans eb⟩ y (ball_subset_ball eb hy),rate⟩
end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_true_old_reference_pays_bounded_development_radial_speed_sqrt_radius_angular_diameter_and_the_original_lapse_decay_from_its_own_zero_sheet
