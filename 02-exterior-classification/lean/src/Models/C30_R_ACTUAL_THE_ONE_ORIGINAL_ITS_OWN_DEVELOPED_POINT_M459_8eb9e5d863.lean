import TOD2_C30R_ACTUAL_THE_SAME_OLD_TRUE_ANGULAR_REFERENCE_ROOM_PAYS_ITS_OWN_STATIC_RADIAL_ANGULAR_AND_LAPSE_PRICES_WITHOUT_FINAL_HEIGHT_JETS_M458
import TOD2_C30R_ACTUAL_COMPACT_CONNECTED_OLD_ANGULAR_ROOMS_WITH_LOCAL_SQRT_RADIUS_PRICE_FORCE_ONE_TRUE_STATIC_DEVELOPMENT_LIMIT_WITHOUT_A_GLOBAL_SPHERE_RECHART_M455

/-! This conclusion is on one genuine original compact reference end.
The developing map and lapse are evaluated at the physical old
reference points, not at a replacement model. Their limits need no
single global angular chart and no final-height asymptotics. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function Tod4 RestHarmonic SpinClifford PairedGeometry MPCenters ConverseGlue StationaryRotation ChartCovariance
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15500000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
local notation "V" => ℝ×ℝ
local notation "X" => ℝ×(ℝ×ℝ)

private theorem static_reference_sqrt_exp (s:ℝ):Real.sqrt (Real.exp (-s))=Real.exp (-(1/2:ℝ)*s):=by
  have k:(Real.exp (-(1/2:ℝ)*s))^2=Real.exp (-s):=by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  rw [←k,Real.sqrt_sq (Real.exp_pos _).le]

theorem kn_actual_the_genuine_compact_connected_static_end_has_one_development_limit_and_uniform_true_positive_lapse_decay_from_the_same_old_reference_rooms
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ)
    (F:MetricField M) (inv:∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ C u F z)
    (Y:OrbitSpace H.flow H.outside→SpaceModel)
    (reg:∀q y,y∈(C.chart q).target→ContDiffAt ℝ ∞ (Y∘(C.chart q).symm) y ∧
      (actualNativeSpatialJacobian (Y∘(C.chart q).symm) y).transpose*actualNativeSpatialJacobian (Y∘(C.chart q).symm) y=
        Real.exp (u ((C.chart q).symm y))^2 • C.metric q y)
    {Ω:Type*} [TopologicalSpace Ω] [CompactSpace Ω] [PreconnectedSpace Ω]
    (j:ℝ×Ω→M) (a:Ω) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let N:=actualRecoveryOriginalOrbitLapse H u
    let Z:=actualRecoveryExtendDOC H (0:SpaceModel) (Y∘H.actualOrbitProjection)
    let c:=fun s:ℝ=>fun w:Ω=>j (Real.exp (-s),w)
    let f:=fun s w=>Z (c s w)
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q) →
    (∀w:Ω,∃(e:OpenPartialHomeomorph Ω V) (O:Set X) (p:M),w∈e.source ∧
      IsOpen O ∧ ((0:ℝ),e w)∈O ∧
      let J:=fun z:X=>j (z.1,e.symm z.2)
      let T:=fun z=>D.a⁻¹ • H.T (J z)
      let F₀:=fun z=> -(H.g (J z) (T z) (T z))
      let L:=fun z=>mfderiv 𝓘(ℝ,X) STModel J z
      let G:=fun (z:X) (a b:X)=>F₀ z*H.g (J z) (L z a) (L z b)+
        H.g (J z) (T z) (L z a)*H.g (J z) (T z) (L z b)
      (∀z∈O,J z∈(extChartAt STModel p).source) ∧ ContMDiffOn 𝓘(ℝ,X) STModel ∞ J O ∧
      (∀z∈O,0<z.1→J z∈H.outside) ∧
      ∀y,((0:ℝ),y)∈O→F₀ (0,y)=0 ∧ ∀v w:V,G (0,y) (0,v) (0,w)=0) →
    ∃P:SpaceModel,∃T≥0,∃C≥0,∃A≥0,
      (∀s≥T,∀w,c s w∈H.outside ∧ ‖f s w-P‖≤C*Real.exp (-(1/2:ℝ)*s) ∧
        N (c s w)≤A*Real.exp (-(1/2:ℝ)*s)) ∧
      ∀W:Set SpaceModel,W∈𝓝 P→∃B≥T,∀s≥B,∀w,f s w∈W := by
  classical
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro N Z c f ss wc rooms
  have localRead(w:Ω):∃U:Set Ω,IsOpen U ∧ w∈U ∧ ∃T≥(0:ℝ),∃L≥0,∃K≥0,∃A≥0,
      (∀s≥T,ContDiffAt ℝ ∞ (fun s=>f s w) s ∧ ‖deriv (fun s=>f s w) s‖≤L*Real.exp (-s)) ∧
      ∀s≥T,∀v∈U,c s v∈H.outside ∧ ‖f s v-f s w‖≤K*Real.exp (-(1/2:ℝ)*s) ∧
        N (c s v)≤A*Real.exp (-(1/2:ℝ)*s):=by
    obtain ⟨e,O,p,we,op,pr,ambient,js,entry,zero⟩:=rooms w
    let J:=fun z:X=>j (z.1,e.symm z.2)
    obtain ⟨ε,ep,L,L0,K,K0,A,A0,paid⟩:=
      kn_actual_the_same_true_old_reference_pays_bounded_development_radial_speed_sqrt_radius_angular_diameter_and_the_original_lapse_decay_from_its_own_zero_sheet
        H D σ C u F inv Y reg J O op (e w) pr p ambient js entry ss wc zero
    let Q:=e.source∩e ⁻¹' ball (e w) ε
    have Qo:IsOpen Q:=e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
    have wQ:w∈Q:=⟨we,mem_ball_self ep⟩
    obtain ⟨R,hr⟩:=eventually_atTop.mp (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (Iio_mem_nhds ep))
    let T:=max R 0
    have sm(s:ℝ)(hs:T≤s):Real.exp (-s)∈Ioc (0:ℝ) ε:=⟨Real.exp_pos _,(hr s ((le_max_left _ _).trans hs)).le⟩
    refine ⟨Q,Qo,wQ,T,le_max_right _ _,L,L0,K,K0,A,A0,?_,?_⟩
    · intro s hs
      let r:=fun t:ℝ=>Real.exp (-t)
      let b:=fun v:ℝ=>Z (J (v,e w))
      have id:(fun t=>f t w)=b∘r:=by
        funext v
        change Z (j (Real.exp (-v),w))=Z (j (Real.exp (-v),e.symm (e w)))
        rw [e.left_inv we]
      have sc:ContDiffAt ℝ ∞ r s:=by unfold r;fun_prop
      have dr:HasDerivAt r (-(r s)) s:=by
        have d := (Real.hasDerivAt_exp (-s)).comp s ((hasDerivAt_id (𝕜:=ℝ) s).neg)
        simpa only [r,Function.comp_def,mul_neg,mul_one] using d
      have test:=paid (r s) (sm s hs)
      have bt : ContDiffAt ℝ ∞ b (r s) := test.1
      have df:deriv (b∘r) s=-(r s) • deriv b (r s):=by
        have bd : DifferentiableAt ℝ b (r s) := bt.differentiableAt (by simp)
        have cd := bd.hasFDerivAt.comp_hasDerivAt s dr
        calc
          deriv (b∘r) s = fderiv ℝ b (r s) (-(r s)) := cd.deriv
          _=fderiv ℝ b (r s) ((-(r s)) • (1:ℝ)):=by simp [smul_eq_mul]
          _=_:=by rw [map_smul] <;> rfl
      rw [id]
      refine ⟨test.1.comp s sc,?_⟩
      rw [df,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (Real.exp_pos _),mul_comm]
      exact mul_le_mul_of_nonneg_right test.2.1 (Real.exp_pos _).le
    · intro s hs v hv
      obtain ⟨ins,pos,cost⟩:= (paid (Real.exp (-s)) (sm s hs)).2.2 (e v) hv.2
      have en:J (Real.exp (-s),e v)=c s v:=by change j (_,e.symm (e v))=j (_,v);rw [e.left_inv hv.1]
      have ew:J (Real.exp (-s),e w)=c s w:=by change j (_,e.symm (e w))=j (_,w);rw [e.left_inv we]
      change ‖Z (J (Real.exp (-s),e v))-Z (J (Real.exp (-s),e w))‖≤K*Real.sqrt (Real.exp (-s)) at pos
      change N (J (Real.exp (-s),e v))≤A*Real.sqrt (Real.exp (-s)) at cost
      rw [static_reference_sqrt_exp s,en,ew] at pos
      rw [static_reference_sqrt_exp s,en] at cost
      have entered:J (Real.exp (-s),e v)∈H.outside:=entry _ ins (Real.exp_pos _)
      rw [en] at entered
      exact ⟨entered,pos,cost⟩
  obtain ⟨U,_,_,t,t0,L,L0,_,_,_,_,ray,_⟩:=localRead a
  let d:=deriv (fun s=>f s a)
  have dc:ContinuousOn d (Ici t):=by
    intro s hs
    change ContinuousWithinAt (fun s=>fderiv ℝ (fun s=>f s a) s (1:ℝ)) (Ici t) s
    exact ((((ray s hs).1.fderiv_right (m:=0) (by simp)).clm_apply contDiffAt_const).continuousAt).continuousWithinAt
  have df(s:ℝ)(hs:t≤s):HasDerivAt (fun s=>f s a) (d s) s:=((ray s hs).1.differentiableAt (by simp)).hasDerivAt
  have ang(w:Ω):∃U:Set Ω,IsOpen U ∧ w∈U ∧ ∃B≥t,∃K≥0,∀s≥B,∀v∈U,‖f s v-f s w‖≤K*Real.exp (-(1/2:ℝ)*s):=by
    obtain ⟨O,oo,wo,S,_,_,_,K,K0,_,_,_,hold⟩:=localRead w
    exact ⟨O,oo,wo,max t S,le_max_left _ _,K,K0,fun s hs v hv=>(hold s ((le_max_right _ _).trans hs) v hv).2.1⟩
  obtain ⟨P,B,Bt,C,C0,price,lim⟩:=
    kn_actual_one_true_static_development_converges_uniformly_at_its_real_compact_label_from_its_radial_speed_and_the_same_old_local_angular_prices f t a d L L0 dc df (fun s hs=>(ray s hs).2) ang
  have laps(w:Ω):∃U:Set Ω,IsOpen U ∧ w∈U ∧ ∃T≥0,∃A≥0,∀s≥T,∀v∈U,
      c s v∈H.outside ∧ N (c s v)≤A*Real.exp (-(1/2:ℝ)*s):=by
    obtain ⟨U,uo,wu,T,T0,_,_,_,_,A,A0,_,hold⟩:=localRead w
    exact ⟨U,uo,wu,T,T0,A,A0,fun s hs v hv=>⟨(hold s hs v hv).1,(hold s hs v hv).2.2⟩⟩
  choose Uo oo wo S S0 A A0 cost using laps
  obtain ⟨I,Hc⟩:=(isCompact_univ:IsCompact (univ:Set Ω)).elim_finite_subcover Uo oo (fun v _=> mem_iUnion.mpr ⟨v,wo v⟩)
  let S' := B+∑i∈I,S i
  let A' := ∑i∈I,A i
  have b0:0≤B:=t0.trans Bt
  have bS:B≤S':=le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>S0 i)
  refine ⟨P,S',b0.trans bS,C,C0,A',Finset.sum_nonneg (fun i _=>A0 i),?_,?_⟩
  · intro s hs v
    obtain ⟨i,hi⟩:=mem_iUnion.mp (Hc (mem_univ v))
    obtain ⟨ii,iv⟩:=mem_iUnion.mp hi
    have sI:S i≤S':=(Finset.single_le_sum (fun j _=>S0 j) ii).trans (le_add_of_nonneg_left b0)
    have cd:=cost i s (sI.trans hs) v iv
    have ad:A i≤A':=Finset.single_le_sum (fun j _=>A0 j) ii
    exact ⟨cd.1,price s (bS.trans hs) v,cd.2.trans (mul_le_mul_of_nonneg_right ad (Real.exp_pos _).le)⟩
  · intro W wp
    obtain ⟨Q,_,q⟩:=lim W wp
    exact ⟨max Q S',le_max_right _ _,fun s hs=>q s ((le_max_left _ _).trans hs)⟩
end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_compact_connected_static_end_has_one_development_limit_and_uniform_true_positive_lapse_decay_from_the_same_old_reference_rooms
