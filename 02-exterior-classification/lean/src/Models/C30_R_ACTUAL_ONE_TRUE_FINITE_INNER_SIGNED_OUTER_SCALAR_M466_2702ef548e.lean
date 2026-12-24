import TOD2_C30R_ACTUAL_THE_CLOSED_COMPACT_REMAINDER_OF_THE_GENUINE_OPEN_ENDS_PAYS_ALL_NAMED_TAILS_THE_POSITIVE_OLD_ADM_MASS_AND_THE_ONE_ORIGINAL_DYONIC_PHASE_M420
import TOD2_C30R_ACTUAL_THE_TRUE_STATIC_TAILS_AND_THEIR_MEASURED_SAME_DEVELOPMENT_LIMITS_GIVE_ALL_DISTINCT_PUNCTURES_WITHOUT_HIDDEN_CYLINDER_SPEED_ASSUMPTIONS_M462
import TOD2_C30R_ACTUAL_THE_HODGE_POSITIVE_ORBIT_ATLAS_USES_THE_SAME_MARKED_ADM_FINITE_FIBER_SEED_WITH_ITS_REAL_PHYSICAL_SECTION_GRAM_AND_AT_MOST_ONE_TRUE_SPATIAL_REFLECTION_M152

/-! The genuine names and one closed compact remainder already belong
to the old physical maximal graph. Open logarithmic end products with
one closed deeper tail each transfer that compactness to all later
round cuts. Only the topology is constructed here: the optical end
limits are read later in the actual metric and no height bound for the
second maximal graph appears. The outer chart retains its exact
original sign choice and original Ernst scalar. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4 RestHarmonic SpinClifford SpinObstruction
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

variable {M S Ω:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [TopologicalSpace Ω] [CompactSpace Ω]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_same_genuine_open_end_products_and_old_closed_remainder_supply_the_entire_static_topological_book_and_the_true_signed_outer_Ernst_growth
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {k:ℕ} {u:(OrbitSpace H.flow H.outside)→ℝ} {e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K:RestMassActualOneGraphNativeADMBook H τ D u e) (tag:K.hasNativeWindows)
    (cutMark:∀y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (ends:RestMassActualFinitePhysicalGraphEndsWithClosedCore K (Fin k))
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (o:(OrbitSpace H.flow H.outside))
    (signed:A.chart o=e ∨ A.chart o=knActualReflectedPhysicalOrbitChart e)
    (R₀:ℝ) (later:max K.late.R D.productRadius<R₀)
    (I:Fin k→OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×Ω))
    (start low:Fin k→ℝ) (st:∀i,low i<start i)
    (val:∀i,(I i).target=Ioi (low i) ×ˢ (univ:Set Ω))
    (sameLabel:∀i,(I i).source⊆(ends.P i).U)
    (closed:∀i,IsClosed {q|q∈(I i).source ∧ start i≤(I i q).1})
    (realLabel:∀i,∃n:ℕ,∀q∈knActualTrueOpenPhysicalInnerTail (ends.P i) n,
      q∈(I i).source ∧ start i≤(I i q).1) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ContMDiff CutModel RModel ∞ u →
    ∃E:KnActualStaticEndTopologicalReceipt (A.chart o).symm R₀ k Ω,
      (∀i,E.cylinder i=(I i).symm) ∧ (∀i,E.start i=start i) ∧
      (∀i s,s≥start i→actualRecoveryTail (E.cylinder i) s={q|q∈(I i).source ∧ s<(I i q).1}) ∧
      ∀L:ℝ,∃R:ℝ,∀y:SpaceModel,R≤‖y‖→L<knActualPhysicalOriginalRadialPotential H D ((A.chart o).symm y) := by
  classical
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro smooth
  let Q:=OrbitSpace H.flow H.outside
  let out:=A.chart o
  let base₀:=max K.late.R D.productRadius
  have RK:K.late.R<R₀:=(le_max_left _ _).trans_lt later
  have ws:out.source=e.source:=by
    change (A.chart o).source=e.source
    rcases signed with s|s
    · rw [s]
    · rw [s]
      ext x
      change (x∈e.source ∧ e x∈(univ:Set SpaceModel)) ↔ x∈e.source
      simp only [mem_univ,and_true]
  have wn(q:Q):‖out q‖=‖e q‖:=by
    rcases signed with s|s
    · exact congrArg (fun f:OpenPartialHomeomorph Q SpaceModel=>‖f q‖) s
    · change ‖A.chart o q‖=‖e q‖
      rw [s]
      exact knActualSpatialDomainHodgeSignIsometry.norm_map (e q)
  have outTarget:{y:SpaceModel|R₀≤‖y‖}⊆out.target:=by
    intro y hy
    have hy':K.late.R<‖y‖:=RK.trans_le hy
    rcases signed with s|s
    · change y∈(A.chart o).target
      rw [s,←K.chartEq]
      exact K.endChart hy'
    · change y∈(A.chart o).target
      rw [s]
      change y∈(univ:Set SpaceModel) ∧ knActualSpatialDomainSignFlip.symm y∈e.target
      refine ⟨mem_univ _,?_⟩
      rw [←K.chartEq]
      apply K.endChart
      change K.late.R < ‖knActualSpatialDomainHodgeSignIsometry y‖
      simpa only [LinearIsometryEquiv.norm_map] using hy'
  have sep:Pairwise (fun i j=>Disjoint (I i).source (I j).source):=
    fun i j hij=>(ends.separate hij).mono (sameLabel i) (sameLabel j)
  choose n rLabel using realLabel
  let ell:=fun i:Fin k=>(ends.P i).base+(n i:ℝ)
  have base(i:Fin k):(ends.P i).base≤ell i:=le_add_of_nonneg_right (Nat.cast_nonneg _)
  let Core:Set Q:={q|¬(q∈e.source ∧ R₀<‖e q‖) ∧
    ∀i,¬(q∈(ends.P i).U ∧ ell i<(ends.P i).σ q)}
  have compactK:IsCompact Core:=by simpa only [K.chartEq] using ends.compactCore R₀ RK ell base
  have cover(q:Q):q∈Core ∨ (q∈out.source ∧ R₀≤‖out q‖) ∨
      ∃i,q∈(I i).source ∧ start i≤(I i q).1:=by
    by_cases after:q∈e.source ∧ R₀<‖e q‖
    · exact Or.inr (Or.inl ⟨ws.symm ▸ after.1,by rw [wn];exact after.2.le⟩)
    · by_cases inside:∃i,q∈(ends.P i).U ∧ ell i<(ends.P i).σ q
      · obtain ⟨i,hi,hb⟩:=inside
        exact Or.inr (Or.inr ⟨i,rLabel i q ⟨hi,hb⟩⟩)
      · exact Or.inl ⟨after,fun i hi=>inside ⟨i,hi⟩⟩

  let U := fun i=> (I i).source
  let read := fun i (q:Q)=>(I i q).1
  let T := fun i s=>{q:Q|q∈U i ∧ s<read i q}
  let closedStep := fun i s=>{q:Q|q∈U i ∧ s≤read i q}
  let outerTail:=fun R=>{q:Q|q∈out.source ∧ R<‖out q‖}
  have target(i:Fin k)(s:ℝ)(h:low i<s)(a:Ω):(s,a)∈(I i).target:=by
    rw [val i];exact ⟨h,mem_univ _⟩
  have cut(i:Fin k)(s:ℝ)(hs:start i≤s):actualRecoveryTail (I i).symm s=T i s:=by
    ext q;constructor
    · rintro ⟨⟨t,a⟩,⟨h,_⟩,rfl⟩
      have tt:=target i t (((st i).trans_le hs).trans (show s<t from h)) a
      exact ⟨(I i).map_target tt,by change s<((I i) ((I i).symm (t,a))).1; rw [(I i).right_inv tt];exact h⟩
    · intro h
      exact ⟨I i q,⟨h.2,mem_univ _⟩,(I i).left_inv h.1⟩
  have cutClosed(i:Fin k)(s:ℝ)(hs:start i≤s):
      actualRecoveryTail (I i).symm s ∪ actualRecoveryTransverseCut (I i).symm s=closedStep i s:=by
    rw [cut i s hs]
    ext q;constructor
    · rintro (h|⟨⟨t,a⟩,⟨ht,_⟩,rfl⟩)
      · exact ⟨h.1,h.2.le⟩
      · have h : t=s := ht
        subst t
        have tt:=target i s ((st i).trans_le hs) a
        exact ⟨(I i).map_target tt,by change s≤((I i) ((I i).symm (s,a))).1;rw [(I i).right_inv tt]⟩
    · intro h
      rcases lt_or_eq_of_le h.2 with hh|hh
      · exact Or.inl ⟨h.1,hh⟩
      · exact Or.inr ⟨I i q,⟨hh.symm,mem_univ _⟩,(I i).left_inv h.1⟩
  have openT(i:Fin k)(s:ℝ):IsOpen (T i s):=
    (I i).continuousOn.fst.isOpen_inter_preimage (I i).open_source isOpen_Ioi
  have openD(i:Fin k)(s:ℝ)(hs:start i≤s):IsOpen (closedStep i s)ᶜ:=by
    have eq:(closedStep i s)ᶜ=(closedStep i (start i))ᶜ ∪ {q:Q|q∈U i ∧ read i q<s}:=by
      ext q;constructor
      · intro h
        by_cases H:q∈closedStep i (start i)
        · exact Or.inr ⟨H.1,lt_of_not_ge (fun hh=>h ⟨H.1,hh⟩)⟩
        · exact Or.inl H
      · rintro (h|h) j
        · exact h ⟨j.1,hs.trans j.2⟩
        · exact (not_le_of_gt h.2) j.2
    rw [eq]
    exact (closed i).isOpen_compl.union
      ((I i).continuousOn.fst.isOpen_inter_preimage (I i).open_source isOpen_Iio)
  have outerEq(R:ℝ)(h:R₀≤R)(n:ℕ):actualWrittenOuterTail out.symm R n=outerTail (R+(n:ℝ)):=by
    unfold actualWrittenOuterTail
    ext q;constructor
    · rintro ⟨y,hy,rfl⟩
      have hh:R₀≤‖y‖ := h.trans ((le_add_of_nonneg_right (Nat.cast_nonneg n)).trans hy.le)
      have tg:=outTarget hh
      exact ⟨out.map_target tg,by change R+(n:ℝ)<‖out (out.symm y)‖;rw [out.right_inv tg];exact hy⟩
    · intro hq
      exact ⟨out q,hq.2,out.left_inv hq.1⟩
  have compactEvery(R:ℝ)(RR:R₀≤R)(n:ℕ):
      IsCompact ((⋃i,actualRecoveryTail (I i).symm (start i+(n:ℝ))) ∪ actualWrittenOuterTail out.symm R n)ᶜ:=by
    let c:=fun i=>start i+(n:ℝ)
    let r:=R+(n:ℝ)
    have cr(i:Fin k):start i≤c i:=le_add_of_nonneg_right (Nat.cast_nonneg n)
    have rr:R₀≤r:=RR.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
    let J:=fun i=>Icc (start i) (c i) ×ˢ (univ:Set Ω)
    let J₀:={y:SpaceModel | R₀≤‖y‖ ∧ ‖y‖≤r}
    have ji(i:Fin k):J i⊆(I i).target:=fun w h=>target i w.1 ((st i).trans_le h.1.1) w.2
    have jI(i:Fin k):IsCompact ((I i).symm '' J i):=
      (isCompact_Icc.prod isCompact_univ).image_of_continuousOn ((I i).continuousOn_symm.mono (ji i))
    have j₀:IsCompact (out.symm '' J₀):=by
      have c0:IsCompact J₀:=by
        rw [show J₀=closedBall (0:SpaceModel) r ∩ {y:SpaceModel|R₀≤‖y‖} by
          ext x;simp only [J₀,mem_setOf_eq,mem_inter_iff,mem_closedBall_zero_iff];exact and_comm]
        exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
      exact c0.image_of_continuousOn (out.continuousOn_symm.mono (fun _ hh=>outTarget hh.1))
    have eq:(⋃i,actualRecoveryTail (I i).symm (start i+(n:ℝ))) = ⋃i,T i (c i):=by
      congr 1
      funext i
      exact cut i (c i) (cr i)
    rw [eq,outerEq R RR n]
    change IsCompact ((⋃i,T i (c i)) ∪ outerTail r)ᶜ
    have oc:IsOpen (outerTail r):=out.continuousOn.norm.isOpen_inter_preimage out.open_source isOpen_Ioi
    refine ((compactK.union j₀).union (isCompact_iUnion jI)).of_isClosed_subset
      ((isOpen_iUnion (fun i=>openT i (c i))).union oc).isClosed_compl ?_
    intro q hq
    rcases cover q with ink|outQ|⟨i,inQ,hQ⟩
    · exact Or.inl (Or.inl ink)
    · have hh:‖out q‖≤r := le_of_not_gt (fun z=>hq (Or.inr ⟨outQ.1,z⟩))
      exact Or.inl (Or.inr ⟨out q,⟨outQ.2,hh⟩,out.left_inv outQ.1⟩)
    · have hh:read i q≤c i := le_of_not_gt (fun z=>hq (Or.inl (mem_iUnion.mpr ⟨i,inQ,z⟩)))
      exact Or.inr (mem_iUnion.mpr ⟨i,I i q,⟨⟨hQ,hh⟩,mem_univ _⟩,(I i).left_inv inQ⟩)
  let E:KnActualStaticEndTopologicalReceipt out.symm R₀ k Ω:={
    cylinder:=fun i=>(I i).symm
    height:=read
    start:=start
    cont:=fun i=>(I i).continuousOn_symm.mono (fun w hw=>target i w.1 ((st i).trans_le hw.1) w.2)
    ht:=fun i s hs u=>congrArg Prod.fst ((I i).right_inv (target i s ((st i).trans_le hs) u))
    tailOpen:=fun i s hs=>(cut i s hs).symm ▸ openT i s
    sideOpen:=fun i s hs=>(cutClosed i s hs).symm ▸ openD i s hs
    separate:=by intro i j ij s t hs ht; rw [cut i s hs,cut j t ht];exact (sep ij).mono (fun _ h=>h.1) (fun _ h=>h.1)
    compactCore:=compactEvery }
  have radial:=kn_actual_the_original_open_end_decomposition_with_closed_compact_remainders_gives_all_named_tails_the_positive_original_ADM_mass_and_the_same_physical_charge_phase H D K tag cutMark ends smooth
  obtain ⟨_,_,_,_,_,_,_,_,_,_,far,_⟩:=radial
  refine ⟨E,fun _=>rfl,fun _=>rfl,cut,?_⟩
  intro L
  obtain ⟨n,high⟩:=far L
  let R:=R₀+(n:ℝ)+1
  have hin:(R₀:ℝ)≤R:=by dsimp [R];linarith only [Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨R,fun y hy=>?_⟩
  let q:=out.symm y
  have yt:y∈out.target:=outTarget (hin.trans hy)
  have qs:q∈e.source:=ws ▸ out.map_target yt
  have hq:‖e q‖=‖y‖:=(wn q).symm.trans (congrArg norm (out.right_inv yt))
  refine high q ⟨qs,?_⟩
  change base₀+(n:ℝ)<‖e q‖
  rw [hq]
  have before : base₀<R₀ := later
  have hR:base₀+(n:ℝ)<R:=by dsimp only [R]; linarith only [before]
  exact hR.trans_le hy


/-! A real material reference may have a different radius and angular
address than the old marked end product. A cofinal inclusion of actual
events is sufficient. No equality of their depths and no smoothness
of the comparison is imposed. -/
theorem kn_actual_the_same_label_cofinal_inclusion_transfers_the_old_material_static_limit_and_lapse_to_every_point_of_its_true_product
    {Q Ω:Type*} [TopologicalSpace Q] [TopologicalSpace Ω] {k:ℕ}
    {outer:SpaceModel→Q} {R:ℝ} (E:KnActualStaticEndTopologicalReceipt outer R k Ω)
    (Ξ:Fin k→Type*) (J:∀i,ℝ×Ξ i→Q) (Y:Q→SpaceModel) (N:Q→ℝ)
    (cofinal:∀(i:Fin k) (a:ℝ),∃b:ℝ,∀t≥b,∀ang:Ω,∃s≥a,∃y:Ξ i,E.cylinder i (t,ang)=J i (s,y))
    (rate:∀i,∃p:SpaceModel,∃S M L:ℝ,∀s≥S,∀z:Ξ i,
      ‖Y (J i (s,z))-p‖≤M*Real.exp (-(1/2:ℝ)*s) ∧ N (J i (s,z))≤L*Real.exp (-(1/2:ℝ)*s)) :
    (∀i,∃p:SpaceModel,∀V:Set SpaceModel,V∈𝓝 p→∃S:ℝ,∀s≥S,∀z,Y (E.cylinder i (s,z))∈V) ∧
    (∀i ε,0<ε→∃S:ℝ,∀s≥S,∀z,N (E.cylinder i (s,z))<ε) := by
  have vanish(A ε:ℝ)(ep:0<ε):∃T:ℝ,∀s≥T,A*Real.exp (-(1/2:ℝ)*s)<ε:=by
    have T:Tendsto (fun s:ℝ=>(1/2:ℝ)*s) atTop atTop:=tendsto_id.const_mul_atTop (by norm_num)
    have d:Tendsto (fun s:ℝ=>A*Real.exp (-(1/2:ℝ)*s)) atTop (𝓝 0):=by
      simpa only [Function.comp_apply,neg_mul,mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp T).const_mul A
    exact eventually_atTop.mp (d.eventually (Iio_mem_nhds ep))
  constructor
  · intro i
    obtain ⟨p,S,M,L,r⟩:=rate i
    refine ⟨p,fun V hV=>?_⟩
    obtain ⟨ε,ep,ball⟩:=Metric.mem_nhds_iff.mp hV
    obtain ⟨T,d⟩:=vanish M ε ep
    obtain ⟨B,deep⟩:=cofinal i (max T S)
    refine ⟨B,fun t ht z=>?_⟩
    obtain ⟨s,hs,y,ey⟩:=deep t ht z
    apply ball
    rw [Metric.mem_ball,dist_eq_norm,ey]
    exact (r s ((le_max_right _ _).trans hs) y).1.trans_lt (d s ((le_max_left _ _).trans hs))
  · intro i ε ep
    obtain ⟨p,S,M,L,r⟩:=rate i
    obtain ⟨T,d⟩:=vanish L ε ep
    obtain ⟨B,deep⟩:=cofinal i (max T S)
    refine ⟨B,fun t ht z=>?_⟩
    obtain ⟨s,hs,y,ey⟩:=deep t ht z
    rw [ey]
    exact (r s ((le_max_right _ _).trans hs) y).2.trans_lt (d s ((le_max_left _ _).trans hs))

end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_genuine_open_end_products_and_old_closed_remainder_supply_the_entire_static_topological_book_and_the_true_signed_outer_Ernst_growth

#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_label_cofinal_inclusion_transfers_the_old_material_static_limit_and_lapse_to_every_point_of_its_true_product
