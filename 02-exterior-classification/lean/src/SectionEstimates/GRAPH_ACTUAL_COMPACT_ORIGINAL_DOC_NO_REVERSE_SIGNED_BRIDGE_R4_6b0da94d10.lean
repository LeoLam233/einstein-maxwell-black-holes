import TOD4_S1_ACTUAL_COMPACT_NO_BRIDGE_PRODUCES_TRUE_WIDER_SIGN_BANDS_R6
import TOD4_S1_ACTUAL_STRONG_CAUSAL_COMPACT_EXCLUDES_CLOCKED_HALF_LINE
import TOD4_TOD5_S1_ACTUAL_ROUGH_AMBIENT_NATIVE_CAUSAL_REACH_AND_PUSHUP_R4
import DOC_ACTUAL_RELATIVE_CAUSAL_CLOSED_GRAPH_R2

open Set Filter Function Metric MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private theorem actualGraph_reach_right_from_one_closed_physical_clock_condition
    (a b : ℝ) (ab : a≤b) (J : Set ℝ) (JC : IsClosed J) (ja : a∈J)
    (step : ∀ x∈Icc a b,x∈J→∃ δ>0,∀ y∈Icc x b,dist y x<δ→y∈J) :
    b∈J := by
  let U := Icc a b∩J
  have A : a∈U := ⟨⟨le_rfl,ab⟩,ja⟩
  have C : IsCompact U := isCompact_Icc.inter_right JC
  obtain ⟨x,X,hi⟩ := C.exists_isMaxOn ⟨a,A⟩ continuous_id.continuousOn
  have eq : x=b := by
    apply le_antisymm X.1.2
    by_contra h
    have xb : x<b := lt_of_not_ge h
    obtain ⟨δ,δp,H⟩ := step x X.1 X.2
    let y := min b (x+δ/2)
    have xy : x<y := lt_min xb (by linarith)
    have yb : y≤b := min_le_left _ _
    have close : dist y x<δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr xy.le)]
      have sm : y≤x+δ/2 := min_le_right _ _
      linarith
    have Y : y∈U := ⟨⟨X.1.1.trans xy.le,yb⟩,H y ⟨xy.le,yb⟩ close⟩
    exact (not_lt_of_ge (show y≤x from hi Y)) xy
  exact eq ▸ X.2

/-- In an arbitrary true open original domain, the same rough arc
is represented by relative physical normal geodesic pieces. The
normal room is chosen inside the domain before the logarithm. -/
theorem ClassificationInput.actualGraph_same_rough_limit_has_its_true_relative_causal_order_locally
    (H : ClassificationInput (M:=M) (S:=S)) {D K : Set M} {b : ℝ→M} {l t : ℝ}
    (Do : IsOpen D) (KD : K⊆D)
    (A : ActualS1SameOriginalRoughCausalArc H K b l) (T : t∈Ioo (0:ℝ) l) :
    ∃ r>0,∀ a∈ball t r,∀ d∈ball t r,a≤d→
      ∃ (adoc : b a∈D) (ddoc : b d∈D),
        CausalIn H.g H.timeDirection D ⟨b a,adoc⟩ ⟨b d,ddoc⟩ := by
  obtain ⟨p,r,m,L,ell,r0,_m0,inner,src,lip,jet,_pace⟩ := A.2.2.2 t T
  let e := extChartAt STModel p
  let w := e∘b
  let z := w t
  let O := e.target∩e.symm⁻¹'D
  have Oo : IsOpen O := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) Do
  have bS : b t∈e.source := src (mem_ball_self r0)
  have zD : z∈O := by
    refine ⟨e.map_source bS,?_⟩
    change e.symm z∈D
    rw [show e.symm z=b t from e.left_inv bS]
    exact KD (A.2.2.1 ⟨T.1.le,T.2.le⟩)
  obtain ⟨G⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz p O Oo inter_subset_left z zD
  obtain ⟨B⟩ := G.normalBox_exists
  have cone : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p) :=
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction p inter_subset_left
  have wc : ContinuousAt w t :=
    ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds bS)).comp A.2.1.continuousAt
  have E : ∀ᶠ s in 𝓝 t,w s∈ball z B.r ∧ s∈ball t r :=
    (wc.tendsto.eventually (ball_mem_nhds z B.r_pos)).and (ball_mem_nhds t r0)
  obtain ⟨δ,δ0,Q⟩ := Metric.eventually_nhds_iff.mp E
  refine ⟨δ,δ0,fun a aN d dN ad=>?_⟩
  have sub (s : ℝ) (U : s∈Icc a d) : dist s t<δ := by
    have h₁ : |a-t|<δ := by simpa only [mem_ball,Real.dist_eq] using aN
    have h₂ : |d-t|<δ := by simpa only [mem_ball,Real.dist_eq] using dN
    rw [Real.dist_eq,abs_lt]
    exact ⟨(abs_lt.mp h₁).1.trans_le (sub_le_sub_right U.1 t),
      (sub_le_sub_right U.2 t).trans_lt (abs_lt.mp h₂).2⟩
  have wa : LipschitzOnWith L w (Icc a d) := lip.mono (fun s U=>(Q (sub s U)).2)
  have ja : ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a d→
      ∃ v,HasDerivAt w v s ∧ ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p) (w s) v := by
    filter_upwards [jet] with s J U
    obtain ⟨F,C⟩ := J (Q (sub s (Ioo_subset_Icc_self U))).2
    exact ⟨deriv w s,F.hasDerivAt,C⟩
  have trace := chart_lipschitz_causal_trace_from_actual_local_segment
    (coordTensor H.g p) (writtenTime H.timeDirection p) z B.r a d B.r_pos w L wa
    (fun s U=>(Q (sub s U)).1) ja
  have aD := KD (A.2.2.1 (Ioo_subset_Icc_self (inner (Q aN).2)))
  have dD := KD (A.2.2.1 (Ioo_subset_Icc_self (inner (Q dN).2)))
  refine ⟨aD,dD,?_⟩
  have C := actualS1_rough_native_normal_room_gives_actual_causal_relation
    H.g H.timeDirection p (D:=D) (O:=O) inter_subset_left (fun _ U=>U.2)
    B cone w a d ad trace
  have ax : e.symm (w a)∈D := (B.point_mem (trace.maps (left_mem_Icc.mpr ad))).2
  have dx : e.symm (w d)∈D := (B.point_mem (trace.maps (right_mem_Icc.mpr ad))).2
  change CausalIn H.g H.timeDirection D ⟨e.symm (w a),ax⟩ ⟨e.symm (w d),dx⟩ at C
  have ea : (⟨e.symm (w a),ax⟩ : D)=⟨b a,aD⟩ :=
    Subtype.ext (e.left_inv (src (Q aN).2))
  have ed : (⟨e.symm (w d),dx⟩ : D)=⟨b d,dD⟩ :=
    Subtype.ext (e.left_inv (src (Q dN).2))
  rw [ea,ed] at C
  exact C

/-- With the endpoints still in the true DOC, its actual closed
finite-piece causal relation keeps both endpoints of the same
bounded rough causal arc. -/
theorem ClassificationInput.actualGraph_same_rough_limit_has_its_true_relative_causal_order_on_the_whole_interval
    (H : ClassificationInput (M:=M) (S:=S)) {K : Set M} {b : ℝ→M} {l : ℝ}
    (KD : K⊆H.outside) (A : ActualS1SameOriginalRoughCausalArc H K b l) :
    ∀ s t,∀ hs : s∈Icc (0:ℝ) l,∀ ht : t∈Icc (0:ℝ) l,s≤t→
      CausalIn H.g H.timeDirection H.outside ⟨b s,KD (A.2.2.1 hs)⟩ ⟨b t,KD (A.2.2.1 ht)⟩ := by
  let c₀ (r : ℝ) := max 0 (min l r)
  have cK (r : ℝ) : c₀ r∈Icc (0:ℝ) l :=
    ⟨le_max_left _ _,max_le A.1.le (min_le_left _ _)⟩
  let c (r : ℝ) : H.outside := ⟨b (c₀ r),KD (A.2.2.1 (cK r))⟩
  have cc₀ : Continuous c₀ := continuous_const.max (continuous_const.min continuous_id)
  have cc : Continuous c := (A.2.1.comp cc₀).subtype_mk _
  have ce (r : ℝ) (R : r∈Icc (0:ℝ) l) : c r=⟨b r,KD (A.2.2.1 R)⟩ := by
    apply Subtype.ext
    change b (max 0 (min l r))=b r
    rw [min_eq_right R.2,max_eq_right R.1]
  let C := CausalIn H.g H.timeDirection H.outside
  have orig (s t : ℝ) (s0 : 0<s) (tl : t<l) (st : s≤t) : C (c s) (c t) := by
    let J := {r : ℝ | C (c s) (c r)}
    have JC : IsClosed J := H.actualRelativeCausal_closedGraph.preimage (continuous_const.prodMk cc)
    apply actualGraph_reach_right_from_one_closed_physical_clock_condition s t st J JC Relation.ReflTransGen.refl
    intro r R rJ
    have rI : r∈Ioo (0:ℝ) l := ⟨s0.trans_le R.1,R.2.trans_lt tl⟩
    obtain ⟨δ,δ0,h⟩ :=
      H.actualGraph_same_rough_limit_has_its_true_relative_causal_order_locally H.actualOutside_isOpen KD A rI
    refine ⟨δ,δ0,fun q Q near=>?_⟩
    obtain ⟨rD,qD,k⟩ := h r (mem_ball_self δ0) q near Q.1
    have qI : q∈Icc (0:ℝ) l := ⟨s0.le.trans (R.1.trans Q.1),Q.2.trans tl.le⟩
    have k' : C (c r) (c q) := by
      rw [ce r (Ioo_subset_Icc_self rI),ce q qI]
      exact k
    exact (show C (c s) (c r) from rJ).trans k'
  intro s t hs ht st
  let a (e : ℝ) := (1-e)*s+e*(l/2)
  let d (e : ℝ) := (1-e)*t+e*(l/2)
  have ac : Continuous a :=
    ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
  have dc : Continuous d :=
    ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
  have a0 : a 0=s := by simp [a]
  have d0 : d 0=t := by simp [d]
  have xy : Tendsto (fun e=>(c (a e),c (d e))) (𝓝[>] (0:ℝ)) (𝓝 (c s,c t)) := by
    have T : Tendsto (fun e=>(c (a e),c (d e))) (𝓝[>] (0:ℝ)) (𝓝 (c (a 0),c (d 0))) :=
      ((cc.comp ac).prodMk (cc.comp dc)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [a0,d0] using T
  have P : ∀ᶠ e in 𝓝[>] (0:ℝ),0<e∧e<1 := by
    have h₀ : ∀ᶠ e in 𝓝[>] (0:ℝ),0<e := self_mem_nhdsWithin
    have h₁ : ∀ᶠ e in 𝓝[>] (0:ℝ),e<1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    exact h₀.and h₁
  have Pc : ∀ᶠ e in 𝓝[>] (0:ℝ),C (c (a e)) (c (d e)) := P.mono fun e E=>by
    have f0 : 0≤1-e := sub_nonneg.mpr E.2.le
    have as0 : 0<a e :=
      add_pos_of_nonneg_of_pos (mul_nonneg f0 hs.1) (mul_pos E.1 (half_pos A.1))
    have dt : d e<l := by
      have L := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ht.2 f0)
        (mul_lt_mul_of_pos_left (half_lt_self A.1) E.1)
      calc
        d e<(1-e)*l+e*l := L
        _=l := by ring
    exact orig (a e) (d e) as0 dt (add_le_add (mul_le_mul_of_nonneg_left st f0) le_rfl)
  have answer : C (c s) (c t) := H.actualRelativeCausal_closedGraph.mem_of_tendsto xy Pc
  rwa [ce s hs,ce t ht] at answer

variable [T2Space M] [SecondCountableTopology M]

set_option maxHeartbeats 11000000 in
/-- C30R's compact causal length estimate for a tube lying in the
interior of the original DOC. A single widened cone on the entire
compact carrier has a finite auxiliary clock cap. Its long-word
contradiction preserves the same physical rough arc, genuine
relative causal order and a positive, bounded chart clock on
every causally convex return room. It does not use the old-cut
achronality or turn a general causal limit into a null generator. -/
theorem ClassificationInput.actualGraph_one_widened_cone_has_a_true_clock_cap_on_every_original_compact_doc_block
    (H : ClassificationInput (M:=M) (S:=S))
    (V : (x : M)→TVec x)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (K : Set M) (KC : IsCompact K) (KD : K⊆H.outside)
    (VF : ∀ x∈K,FutureTimelike H.g H.timeDirection x (V x)) :
    ∃ ε>0,∃ B : ℝ,∀ W : ActualS1WidenedFiniteUnitWord H V ε K,W.t W.n<B := by
  classical
  let room₀ := fun p : K=>Classical.choice
    (H.actualS1_original_frozen_clock_room_at_same_event V p.val VS (VF p.val p.property))
  obtain ⟨N,χ,SC,full,FE⟩ :=
    Tod4.actualS1_original_compact_has_finite_native_observation_with_centers_inside K KC
      (fun p=>(room₀ p).P) (fun p=>(room₀ p).Po) (fun p=>(room₀ p).pP) (fun p=>(room₀ p).Ps)
  let I := {p // p∈N}
  let p := fun i : I=>i.val.val
  let R : ∀ i : I,ActualS1OriginalFrozenClockRoom H V (p i) := fun i=>room₀ i.val
  let F := Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i))
  have SC' (i : I) := (SC i).1
  have SP (i : I) : tsupport (χ i)⊆(R i).P := (SC i).2.2.1
  have SS (i : I) : tsupport (χ i)⊆(extChartAt STModel (p i)).source := (SP i).trans (R i).Ps
  have FS (q : M) : ContDiffOn ℝ ∞ (F∘(extChartAt STModel q).symm) (extChartAt STModel q).target := by
    apply contDiffOn_pi.mpr
    intro i
    exact Tod4.actualS1_ordinary_native_coordinates_read_smooth_cutoff_observation (p i) q (χ i) (SC' i) (SS i)
  have KT (x : M) (X : x∈K) : H.g x (V x) (V x)<0 := (VF x X).1
  obtain ⟨C,price⟩ := ActualS1WidenedFiniteUnitWord.same_physical_unit_word_observation_and_ae
    (H:=H) (V:=V) VS K KC KT F FS
  have ε0 (n : ℕ) : 0<actualS1WiderConePrice n := by unfold actualS1WiderConePrice; positivity
  by_contra bad
  have no (n : ℕ) :
      ∃ W : ActualS1WidenedFiniteUnitWord H V (actualS1WiderConePrice n) K,(n:ℝ)≤W.t W.n := by
    by_contra no'
    exact bad ⟨actualS1WiderConePrice n,ε0 n,n,fun W=>lt_of_not_ge (fun h=>no' ⟨W,h⟩)⟩
  choose W length using no
  let a := fun n=>(W n).curve
  let d := fun n=>(W n).t (W n).n
  have J (n : ℕ) : ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo (0:ℝ) (d n)→
      ActualS1WideUnitNativeJetAt H V (actualS1WiderConePrice n) (a n) s :=
    (price _ (W n)).2
  obtain ⟨b,a',δ,BC,bK,aK,δ0,L,AL,conv,AJ⟩ :=
    H.actualS1_all_native_limits_from_same_longer_compact_physical_words V K KC F FE d length a
      (fun n=>(W n).inside) C (fun n=>(price _ (W n)).1)
      (fun _=>K) (fun _=>KC.isClosed)
      (fun _=>Eventually.of_forall (fun n _ T=>(W n).inside T))
      actualS1WiderConePrice tendsto_one_div_add_atTop_nhds_zero_nat (fun n=>(ε0 n).le) J
  have inK (t : ℝ) (T : 0≤t) : b t∈K := (bK t T).1
  have rough (j : ℕ) (j0 : 0<(j:ℝ)) : ActualS1SameOriginalRoughCausalArc H K b j := by
    have jet (r : ℝ) (Rj : r<(j:ℝ)) :
        ∀ᶠ n in atTop,0≤δ n ∧ ∀ᵐ t ∂(volume : Measure ℝ),t∈Ioo (0:ℝ) r→
          ActualS1WideUnitNativeJetAt H V (δ n) (a' n) t :=
      (AJ j).mono fun _ A=>⟨A.1,A.2.mono (fun _ T X=>T (Ioo_subset_Ioo_right Rj.le X))⟩
    exact H.actualS1_same_bounded_future_wider_observation_limit_is_original_rough_causal V p R χ SC' SP
      K K KC (Subset.refl _) a' b BC (j:ℝ) (j:ℝ) j0 le_rfl (fun t T=>inK t T.1)
      full aK C δ δ0 (L.mono (Icc_subset_Ici_self)) (Eventually.of_forall fun n=>(AL n).lipschitzOnWith)
      (conv j) jet
  let t₀ (t : ℝ) := max t 0+1
  have t₀p (t : ℝ) : 0<t₀ t := by
    have Ht : 0≤max t 0 := le_max_right _ _
    dsimp only [t₀]
    linarith
  have t₀c : Continuous t₀ := (continuous_id.max continuous_const).add continuous_const
  have t₀m : Monotone t₀ := fun _ _ h=>add_le_add (max_le_max_right 0 h) le_rfl
  let f (t : ℝ) : H.outside := ⟨b (t₀ t),KD (inK _ (t₀p t).le)⟩
  let g (x : K) : H.outside := ⟨x.val,KD x.property⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp KC
  have qc : IsCompact (range g) := isCompact_range (continuous_subtype_val.subtype_mk _)
  have fK (t : ℝ) (_ : 0≤t) : f t∈range g :=
    ⟨⟨b (t₀ t),inK _ (t₀p t).le⟩,Subtype.ext rfl⟩
  have fJ (s t : ℝ) (_ : 0≤s) (st : s≤t) : CausalIn H.g H.timeDirection H.outside (f s) (f t) := by
    obtain ⟨j,Jj⟩ := exists_nat_gt (t₀ t)
    have j0 : 0<(j:ℝ) := (t₀p t).trans Jj
    exact H.actualGraph_same_rough_limit_has_its_true_relative_causal_order_on_the_whole_interval KD (rough j j0)
      (t₀ s) (t₀ t) ⟨(t₀p s).le,(t₀m st).trans Jj.le⟩ ⟨(t₀p t).le,Jj.le⟩ (t₀m st)
  apply actualS1_strong_causal_native_compact_forbids_clocked_half_line H.g H.timeDirection
    H.outside H.globally_hyperbolic.1 (range g) qc f fK fJ
  intro q Q
  obtain ⟨x,hx⟩ := Q
  obtain ⟨i,ii⟩ := full x.val x.property
  let B := R i
  let U₀ : Set H.outside := {y | (1/2:ℝ)<χ i y.val}
  let e := extChartAt STModel (p i)
  let r := B.ε*(Real.sqrt B.b)⁻¹
  have r0 : 0<r := mul_pos B.ε0 (inv_pos.mpr (Real.sqrt_pos.mpr B.b0))
  have ZC : Continuous (χ i) := (SC' i).continuous
  have Uo : IsOpen U₀ := isOpen_Ioi.preimage (ZC.comp continuous_subtype_val)
  have Uq : q∈U₀ := by
    rw [←hx]
    change (1/2:ℝ)<χ i x.val
    rw [ii]
    norm_num
  have inClockRoom (y : H.outside) (Y : y∈U₀) : e y.val∈B.K :=
    ((B.inside (SP i (subset_tsupport _ (ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans Y)))))).1
  obtain ⟨T,TL⟩ := B.Kc.exists_bound_of_continuousOn B.ell.continuous.continuousOn
  let h (y : M) := max (1/2:ℝ) (χ i y)
  have hC : Continuous h := continuous_const.max ZC
  have hp (y : M) : 0<h y := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _)
  have Cw : Continuous (fun y=>χ i y • e y) :=
    continuous_snd.comp
      (Tod4.actualS1_original_smooth_cutoff_observation_has_genuine_physical_jets (p i) (χ i) (SC' i) (SS i)).continuous
  let τ (y : H.outside) := B.ell ((h y.val)⁻¹ • (χ i y.val • e y.val))
  have τC : Continuous τ :=
    B.ell.continuous.comp (((hC.inv₀ (fun y=>(hp y).ne')).smul Cw).comp continuous_subtype_val)
  have τR (y : H.outside) (Y : y∈U₀) : τ y=B.ell (e y.val) := by
    change B.ell ((max (1/2:ℝ) (χ i y.val))⁻¹ • (χ i y.val • e y.val))=_
    rw [max_eq_right Y.le,smul_smul,
      inv_mul_cancel₀ (ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans Y)),one_smul]
  have fC : Continuous f := (BC.comp t₀c).subtype_mk _
  refine ⟨U₀,Uo,Uq,τ,T,r,r0,fun y Y=>by rw [τR y Y,←Real.norm_eq_abs]; exact TL _ (inClockRoom y Y),?_⟩
  intro s t s0 st segment
  let Ibound := {u : ℝ | r*(u-s)≤τ (f u)-τ (f s)}
  have IBc : IsClosed Ibound := isClosed_le
    (continuous_const.mul (continuous_id.sub continuous_const)) ((τC.comp fC).sub continuous_const)
  have ss : s∈Ibound := by simp only [Ibound,Set.mem_ofPred_eq,sub_self,mul_zero,le_refl]
  have S := actualGraph_reach_right_from_one_closed_physical_clock_condition s t st Ibound IBc ss
  apply S
  intro u U hU
  have us : 0≤u := s0.trans U.1
  have Y : f u∈U₀ := segment U
  obtain ⟨δ',δ'p,rate⟩ :=
    (H.actualS1_same_physical_observation_limit_uses_frozen_room V p R χ SC' SP K KC
       a' b BC inK aK C δ δ0 L (fun _=>Eventually.of_forall fun n=>(AL n).lipschitzOnWith)
       conv AJ i (t₀ u) (t₀p u) Y).2
  refine ⟨δ',δ'p,fun v Vv close=>?_⟩
  have v0 : 0≤v := us.trans Vv.1
  have Vt : v∈Icc s t := ⟨U.1.trans Vv.1,Vv.2⟩
  have tv : t₀ v∈ball (t₀ u) δ' := by
    change dist (max v 0+1) (max u 0+1)<δ'
    rw [max_eq_left v0,max_eq_left us,Real.dist_eq,show v+1-(u+1)=v-u by ring]
    simpa only [Real.dist_eq] using close
  have P := rate (t₀ u) (mem_ball_self δ'p) (t₀ v) tv (t₀m Vv.1)
  change r*(t₀ v-t₀ u)≤B.ell (e (f v).val-e (f u).val) at P
  have E : t₀ v-t₀ u=v-u := by dsimp only [t₀]; rw [max_eq_left v0,max_eq_left us]; ring
  rw [E,map_sub,←τR (f u) Y,←τR (f v) (segment Vt)] at P
  change r*(u-s)≤τ (f u)-τ (f s) at hU
  change r*(v-s)≤τ (f v)-τ (f s)
  linarith only [hU,P]

set_option maxHeartbeats 7000000 in
/-- The same true original compact DOC tube can be thickened and
widened while retaining the two signed compact faces. A reversed
rough bridge would be one forbidden causal relation in the original
DOC, including both endpoint events. -/
theorem ClassificationInput.actualGraph_compact_original_doc_tube_keeps_a_native_widened_cap_and_the_same_signed_faces
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (K Γ Z F P : Set M) (KC : IsCompact K) (KD : K⊆H.outside)
    (ΓC : IsCompact Γ) (ZC : IsCompact Z) (ZK : Z⊆K) (ΓZ : Γ⊆interior Z) (ΓK : Γ⊆interior K)
    (VF : ∀ x∈K,FutureTimelike H.g H.timeDirection x (V x))
    (FC : IsCompact F) (PC : IsCompact P) (FΓ : F⊆Γ) (PΓ : P⊆Γ) (FP : Disjoint F P)
    (separate : ∀ f∈F,∀ p∈P,∀ fD : f∈H.outside,∀ pD : p∈H.outside,
      ¬CausalIn H.g H.timeDirection H.outside ⟨f,fD⟩ ⟨p,pD⟩) :
    ∃ Z' F' P' : Set M,∃ ε>0,∃ B≥0,
      IsCompact Z' ∧ Γ⊆interior Z' ∧ Z'⊆Z ∧ IsCompact F' ∧ IsCompact P' ∧
      F⊆interior F' ∧ P⊆interior P' ∧ Disjoint F' P' ∧
      (∀ W : ActualS1WidenedFiniteUnitWord H V ε K,W.t W.n≤B) ∧
      ∀ W : ActualS1WidenedFiniteUnitWord H V ε K,
        MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) Z'→W.curve 0∈F'→W.curve (W.t W.n)∉P' := by
  obtain ⟨e,e0,B,cap⟩ :=
    H.actualGraph_one_widened_cone_has_a_true_clock_cap_on_every_original_compact_doc_block V VS K KC KD VF
  have ΓD := ΓK.trans (interior_subset.trans KD)
  have no : ¬∃ (c : ℝ→M) (l : ℝ),ActualS1SameOriginalRoughCausalArc H Γ c l ∧ c 0∈F ∧ c l∈P := by
    rintro ⟨c,l,A,Hf,Hp⟩
    have R := H.actualGraph_same_rough_limit_has_its_true_relative_causal_order_on_the_whole_interval ΓD A
      0 l ⟨le_rfl,A.1.le⟩ ⟨A.1.le,le_rfl⟩ A.1.le
    exact separate _ Hf _ Hp (ΓD (FΓ Hf)) (ΓD (PΓ Hp)) R
  obtain ⟨Z',F',P',ε,ε0,εe,zc,zG,zZ,fc,pc,ff,pp,fp,bridge⟩ :=
    H.actualS1_actual_separation_persists_in_same_wider_compact_neighborhood V VS K Γ Z F P
      KC ΓC ZC ZK ΓZ ΓK VF FC PC FΓ PΓ FP e B e0 (fun W _=>cap W) no
  refine ⟨Z',F',P',ε,ε0,max B 0,le_max_right _ _,zc,zG,zZ,fc,pc,ff,pp,fp,?_ ,bridge⟩
  intro W
  exact (cap (W.sameWordWiderAperture ε0.le εe (fun x X=>(VF x X).1))).le.trans (le_max_left _ _)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualGraph_same_rough_limit_has_its_true_relative_causal_order_locally
#print axioms EMClassification.ClassificationInput.actualGraph_same_rough_limit_has_its_true_relative_causal_order_on_the_whole_interval
#print axioms EMClassification.ClassificationInput.actualGraph_one_widened_cone_has_a_true_clock_cap_on_every_original_compact_doc_block
#print axioms EMClassification.ClassificationInput.actualGraph_compact_original_doc_tube_keeps_a_native_widened_cap_and_the_same_signed_faces
