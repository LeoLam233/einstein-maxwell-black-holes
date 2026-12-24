import C30RSeatSpin.OriginalStaticOpticalTopologyOwnsTheCompleteOldCofinalBook
import C30RSeatSpin.OriginalUnitCountedLogProductsPayTheIntrinsicWholeEndBasisR2
import C30RSeatSpin.OriginalEveryCountedReferenceOfTheSamePureMarkInheritsTheActualStaticLimits
import C30RSeatEndsActualComponentCases
import TOD2_C30R_ACTUAL_ONE_TRUE_FINITE_INNER_PRODUCT_FAMILY_AND_ITS_ORIGINAL_OPEN_END_CORE_PAY_THE_STATIC_TOPOLOGY_AND_THE_SAME_SIGNED_OUTER_SCALAR_M466

/-!
The old maximum section and the genuine counted material ends are compared
by the identity on the original quotient. The selected ADM label is fixed
by the original harmonic inverse and raw far labels. In the physical
static branch all genuine inner marks are pure. Thus the same developed
point and lapse are read on every true old named cylinder, with no input
asserting a matching of the two lists, a common radius, or the inner limits.
-/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Topology Tod4 RestHarmonic SpinClifford PairedGeometry ChartCovariance
open EMClassification.C30RSeatEnds SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem kn_actual_the_same_old_named_cylinders_inherit_all_physical_static_limits_from_the_counted_original_R20_section_without_an_independent_track_or_decay
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {k:ℕ} {u₀:OrbitSpace H.flow H.outside→ℝ}
    {e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K:RestMassActualOneGraphNativeADMBook H τ D u₀ e) (tag:K.hasNativeWindows)
    (cut:∀y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (ends:RestMassActualFinitePhysicalGraphEndsWithClosedCore K (Fin k))
    (R:OriginalC30RSignedDegreeSection H)
    (onto:Surjective (fun p:R.sectionSet=>H.actualOrbitProjection p.val))
    (copies:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (v:∀i,↥(Ioo (0:ℝ) (copies i).a)) (use:∀i,(v i).val<(copies i).use)
    (core:Set (OrbitSpace H.flow H.outside)) (ck:IsCompact core)
    (count:
      let remote:=(Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R
      ∀q,q∉core→q∉H.actualOrbitProjection '' remote→
        Subsingleton ((i:edgeComponents R.sectionSet) × actualSourceBranchFibre (copies i) (v i).val q))
    (noDouble:∀l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside),
      l.point∈H.HplusClosed→l.point∈H.HminusClosed→False)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (o:OrbitSpace H.flow H.outside)
    (signed:C.chart o=e ∨ C.chart o=knActualReflectedPhysicalOrbitChart e)
    (R₀:ℝ) (later:max K.late.R D.productRadius<R₀) (Rpos:0≤R₀)
    (I:Fin k→OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere))
    (start lo:Fin k→ℝ) (st:∀i,lo i<start i)
    (It:∀i,(I i).target=Ioi (lo i) ×ˢ (univ:Set ActualEndUnitSphere))
    (sameLabel:∀i,(I i).source⊆(ends.P i).U)
    (Iclosed:∀i,IsClosed {q|q∈(I i).source ∧ start i≤(I i q).1})
    (realLabel:∀i,∃n:ℕ,∀q∈knActualTrueOpenPhysicalInnerTail (ends.P i) n,
      q∈(I i).source ∧ start i≤(I i q).1)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (u:OrbitSpace H.flow H.outside→ℝ) :
    let Q:=OrbitSpace H.flow H.outside
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    ContMDiff CutModel RModel ∞ u₀ →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q) →
    ∀ (Y:Q→SpaceModel) (F:MetricField M),
      (∀q y,y∈(C.chart q).target→ContDiffAt ℝ ∞ (Y∘(C.chart q).symm) y ∧
        (actualNativeSpatialJacobian (Y∘(C.chart q).symm) y).transpose*
          actualNativeSpatialJacobian (Y∘(C.chart q).symm) y=
          Real.exp (u ((C.chart q).symm y))^2 • C.metric q y) →
      (∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ C u F z) →
      ∃ (A:KnActualStaticEndTopologicalReceipt (C.chart o).symm R₀ k ActualEndUnitSphere)
        (mark:Fin k≃edgeComponents R.sectionSet),
        (∀i,A.cylinder i=(I i).symm) ∧
        (∀i a,0<a→∃ T:ℝ,∀s≥T,∀y,
          ∃ z:↥(Ioo (0:ℝ) (copies (mark i)).a)×↥(mark i).val,
            z.1.val<a ∧ A.cylinder i (s,y)=(copies (mark i)).b z) ∧
        (∀i,∃p:SpaceModel,∀V:Set SpaceModel,V∈𝓝 p→∃T:ℝ,∀s≥T,∀y,Y (A.cylinder i (s,y))∈V) ∧
        (∀i ε,0<ε→∃T:ℝ,∀s≥T,∀y,Real.exp (u (A.cylinder i (s,y)))<ε) ∧
        (∀L:ℝ,∃T:ℝ,∀y:SpaceModel,T≤‖y‖→L<knActualPhysicalOriginalRadialPotential H D ((C.chart o).symm y)) := by
  classical
  intro Q
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  intro oldσ ss Cs Y F Yg pair
  obtain ⟨A,As,Astart,deepRead,far⟩:=
    kn_actual_the_same_genuine_open_end_products_and_old_closed_remainder_supply_the_entire_static_topological_book_and_the_true_signed_outer_Ernst_growth
      H D K tag cut ends C o signed R₀ later I start lo st It sameLabel Iclosed realLabel oldσ
  obtain ⟨r,mods,base,B,rR,Bi,read,sep⟩:=
    the_same_counted_original_material_roster_and_selected_ADM_labels_own_one_intrinsic_cofinal_end_basis R onto copies v use core ck count
  let O:=C.chart o
  have kin : K.late.R<R₀ := (le_max_left _ _).trans_lt later
  have din : D.productRadius<R₀ := (le_max_right _ _).trans_lt later
  have Os : O.source=e.source := by
    change (C.chart o).source=e.source
    rcases signed with ds|flip
    · rw [ds]
    · rw [flip]
      ext x
      change (x∈e.source ∧ e x∈(univ:Set SpaceModel)) ↔ x∈e.source
      simp only [mem_univ,and_true]
  have On (x:Q) : ‖O x‖=‖e x‖ := by
    change ‖C.chart o x‖=‖e x‖
    rcases signed with h|h
    · rw [h]
    · rw [h]
      exact knActualSpatialDomainHodgeSignIsometry.norm_map (e x)
  have Ot:{y:SpaceModel | R₀≤‖y‖}⊆O.target := by
    intro y hy
    have hy':K.late.R<‖y‖:=kin.trans_le hy
    rcases signed with h|h
    · change y∈(C.chart o).target
      rw [h,←K.chartEq]
      exact K.endChart hy'
    · change y∈(C.chart o).target
      rw [h]
      change y∈(univ:Set SpaceModel) ∧ knActualSpatialDomainSignFlip.symm y∈e.target
      refine ⟨mem_univ _,?_⟩
      rw [←K.chartEq]
      exact K.endChart (by
        change K.late.R < ‖knActualSpatialDomainHodgeSignIsometry y‖
        simpa only [LinearIsometryEquiv.norm_map] using hy')
  have Oc(n:ℕ):IsClosed {q:Q | q∈O.source ∧ R₀+(n:ℝ)≤‖O q‖} := by
    have h:=K.closedTail (R₀+(n:ℝ)) (kin.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg n)))
    rw [K.chartEq] at h
    have eq:{q:Q | q∈O.source ∧ R₀+(n:ℝ)≤‖O q‖}={q:Q | q∈e.source ∧ R₀+(n:ℝ)≤‖e q‖}:=by
      ext q
      change (q∈O.source ∧ R₀+(n:ℝ)≤‖O q‖) ↔ (q∈e.source ∧ R₀+(n:ℝ)≤‖e q‖)
      rw [Os,On]
    exact eq.symm ▸ h
  have sepOld(i:Fin k):Disjoint (actualWrittenOuterTail O.symm R₀ 0) (actualRecoveryTail (A.cylinder i) (A.start i)) := by
    refine Set.disjoint_left.mpr ?_
    rintro q ⟨y,hy,eq⟩ hi
    have yr:R₀<‖y‖ := by
      change R₀+((0:ℕ):ℝ)<‖y‖ at hy
      simpa only [Nat.cast_zero,add_zero] using hy
    have yt:=Ot (show y∈{z:SpaceModel | R₀≤‖z‖} from yr.le)
    have hh:q∈O.source:=eq ▸ O.map_target yt
    have yn:‖O q‖=‖y‖:=by rw [←eq,O.right_inv yt]
    have hj:q∈e.source ∧ K.late.R<‖e q‖:=⟨Os ▸ hh,by rw [←On,yn];exact kin.trans yr⟩
    have hs:start i≤A.start i:=(Astart i).symm.le
    have inside:q∈(I i).source := ((deepRead i _ hs) ▸ hi).1
    have hd:=ends.outsideDisjoint i
    rw [K.chartEq] at hd
    exact Set.disjoint_left.mp hd hj (sameLabel i inside)
  have dim:1<Module.rank ℝ SpaceModel := by
    have ff:Module.finrank ℝ SpaceModel=3:=by simp [SpaceModel]
    rw [←Module.finrank_eq_rank,ff]
    norm_num
  letI : PreconnectedSpace ActualEndUnitSphere :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere dim (0:SpaceModel) 1)
  let w:SpaceModel:=EuclideanSpace.single 0 (1:ℝ)
  letI : Nonempty ActualEndUnitSphere := ⟨⟨w,by change dist w 0=1; simp [w,dist_zero_right]⟩⟩
  obtain ⟨old,Ao,Ai⟩:=kn_actual_the_true_static_topology_already_owns_its_full_intrinsic_old_cofinal_basis O R₀ Rpos A Ot Oc sepOld
  obtain ⟨b,raw⟩:=rest_mass_actual_same_harmonic_inverse_raw_label_cofinal
    D.a D.a0 D.m D.u (fun i=>(D.uC i).continuous) D.A D.right r τ
  obtain ⟨n,nb⟩:=exists_nat_gt (b-R₀)
  have fared : old.tail none n ⊆ H.actualTailQuotient '' {u:H.FarLabel|r<‖u.val‖} := by
    intro q h
    rw [Ao n] at h
    have qE:q∈e.source:=Os ▸ h.1
    let y:=e q
    have yr:R₀+(n:ℝ)<‖y‖:=by change R₀+(n:ℝ)<‖e q‖; rw [←On];exact h.2
    have yy:D.productRadius<‖y‖:=din.trans ((le_add_of_nonneg_right (Nat.cast_nonneg n)).trans_lt yr)
    have big:b<‖y‖:=by linarith only [nb,yr]
    let z:=(normOriginalTailFrame.symm ((normOriginalRestActualFourFrame D.a D.a0 D.m).symm
      (D.A.inverseChart (restTimeWrittenSlice τ y)))).2
    obtain ⟨_,lower,_,label⟩:=D.simultaneousCut y yy
    let l:H.FarLabel:=⟨z,lower⟩
    have event:(D.product (0,e.symm y)).val=(D.product (0,H.actualTailQuotient l)).val :=
      (cut y (e.map_source qE)).trans (label l rfl).symm
    have ql:e.symm y=H.actualTailQuotient l := congrArg Prod.snd (D.product.injective (Subtype.ext event))
    exact ⟨l,raw y big,ql.symm.trans (e.left_inv qE)⟩
  have adm:=the_original_far_labels_fix_the_distinguished_end_of_two_cofinal_books_without_identifying_depths old B _ sep ⟨n,fared⟩
  obtain ⟨p,⟨before,_⟩,_⟩:=actual_homeomorphism_gives_a_bijection_of_all_original_cogerm_ends_with_its_inverse_on_every_label
    old B (Homeomorph.refl Q)
  have pn:p none=none:=two_cofinal_image_labels_of_one_connected_end_are_equal old B id (before none) adm
  have ps:p.symm none=none:=by rw [←pn,p.symm_apply_apply]
  have inner(i:Fin k):∃ j,p (some i)=some j:=by
    cases h:p (some i) with
    | none =>
      have bad:(some i:Option (Fin k))=none:=p.injective (h.trans pn.symm)
      cases bad
    | some j => exact ⟨j,rfl⟩
  choose f fs using inner
  have finj:Injective f:=by
    intro i j eq
    exact Option.some.inj (p.injective ((fs i).trans ((congrArg some eq).trans (fs j).symm)))
  have fsurj:Surjective f:=by
    intro j
    cases hh:p.symm (some j) with
    | none =>
      have bad:(some j:Option (edgeComponents R.sectionSet))=none:=p.symm.injective (hh.trans ps.symm)
      cases bad
    | some i =>
      refine ⟨i,Option.some.inj ((fs i).symm.trans ?_)⟩
      rw [←hh,p.apply_symm_apply]
  let mark:=Equiv.ofBijective f ⟨finj,fsurj⟩
  have physicalTrack(i:Fin k)(a:ℝ)(ap:0<a) :
      ∃T:ℝ,∀s≥T,∀y:ActualEndUnitSphere,
        ∃z:↥(Ioo (0:ℝ) (copies (mark i)).a)×↥(mark i).val,
          z.1.val<a ∧ A.cylinder i (s,y)=(copies (mark i)).b z := by
    let j:=mark i
    have image:FollowsPhysicalLabel old B id (some i) (some j) := by
      have h:=before (some i)
      rw [fs i] at h
      exact h
    obtain ⟨m,hm⟩:=exists_nat_gt (-Real.log a-base j)
    obtain ⟨l,hl⟩:=image m
    refine ⟨A.start i+(l:ℝ)+1,fun s hs y=>?_⟩
    have qold:A.cylinder i (s,y)∈old.tail (some i) l := by
      rw [Ai i l]
      exact ⟨(s,y),⟨mem_Ioi.mpr ((lt_add_one _).trans_le hs),mem_univ _⟩,rfl⟩
    have qnew:A.cylinder i (s,y)∈B.tail (some j) m:=hl qold
    rw [Bi j m] at qnew
    obtain ⟨⟨t,z⟩,⟨ht,_⟩,he⟩:=qnew
    have tt:base j+(m:ℝ)<t:=ht
    obtain ⟨r,rr,re⟩:=read j t ((le_add_of_nonneg_right (Nat.cast_nonneg m)).trans tt.le) z
    refine ⟨(r,z),?_,he.symm.trans re⟩
    change r.val<a
    rw [rr,←Real.exp_log ap]
    exact Real.exp_lt_exp.mpr (by linarith only [hm,tt])
  have pure(j:edgeComponents R.sectionSet):∃up:Bool,∀l∈j.val,l.val.point∈(if up then H.Hplus else H.Hminus):=
    (every_physical_component_is_one_ordinary_sign_or_has_an_actual_double_label R j).resolve_left
      (by rintro ⟨l,_,hp,hm⟩;exact noDouble l.val hp hm)
  have nativeLimits(i:Fin k) :
      ∃p:SpaceModel,
        (∀V:Set SpaceModel,V∈𝓝 p→∃ r>0,∀z:↥(Ioo (0:ℝ) (copies (mark i)).a)×↥(mark i).val,
          z.1.val<r→Y ((copies (mark i)).b z)∈V) ∧
        (∀ε>0,∃ r>0,∀z:↥(Ioo (0:ℝ) (copies (mark i)).a)×↥(mark i).val,
          z.1.val<r→Real.exp (u ((copies (mark i)).b z))<ε) := by
    obtain ⟨up,one⟩:=pure (mark i)
    exact kn_actual_every_counting_reference_of_the_same_original_pure_mark_inherits_uniform_static_development_and_lapse_limits_without_a_common_radial_gauge
      up one (copies (mark i)) D σ C u F pair Y Yg ss Cs
  refine ⟨A,mark,As,physicalTrack,?_,?_,far⟩
  · intro i
    obtain ⟨p,whereTo,_⟩:=nativeLimits i
    refine ⟨p,fun V hv=>?_⟩
    obtain ⟨r,rp,pr⟩:=whereTo V hv
    obtain ⟨T,tr⟩:=physicalTrack i r rp
    refine ⟨T,fun s hs y=>?_⟩
    obtain ⟨z,zr,same⟩:=tr s hs y
    rw [same]
    exact pr z zr
  · intro i ε ep
    obtain ⟨_,_,height⟩:=nativeLimits i
    obtain ⟨r,rp,pr⟩:=height ε ep
    obtain ⟨T,tr⟩:=physicalTrack i r rp
    refine ⟨T,fun s hs y=>?_⟩
    obtain ⟨z,zr,same⟩:=tr s hs y
    rw [same]
    exact pr z zr

end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_old_named_cylinders_inherit_all_physical_static_limits_from_the_counted_original_R20_section_without_an_independent_track_or_decay
