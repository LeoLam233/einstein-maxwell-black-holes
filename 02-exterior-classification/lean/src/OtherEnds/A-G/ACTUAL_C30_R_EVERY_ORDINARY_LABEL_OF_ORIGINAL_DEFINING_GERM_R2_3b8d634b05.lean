import TOD6_OTHER_END_ACTUAL_C30R_THE_SELECTED_REAL_SMOOTH_ORDINARY_FINITE_EDGE_OWNS_ITS_CENTERED_OPEN_CHART_AND_SMOOTH_SAME_MARKED_GRAPH_IN_PHYSICAL_EVENTS_ON_AN_ENTIRE_NEIGHBORHOOD_R3
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_TRUE_MARKED_TERMINAL_FINITE_SECTION_LABEL_READS_NEARBY_MEMBERSHIP_IN_THE_WHOLE_SEPARATED_EDGE_EXACTLY_AS_ITS_OWN_PHYSICAL_SMOOTH_SECTION_INTERSECTED_WITH_THE_TWO_ORIGINAL_CLOSED_HORIZONS_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_FITTED_NATIVE_CUT_OF_THE_ORIGINAL_RADIAL_TRUNCATION_PRODUCES_ONE_COMPACT_MIXED_EDGE_WITH_ALL_ITS_INTRINSIC_MARKS_AND_BOTH_CORNER_AXES_ON_ITS_OWN_SELECTED_SMOOTH_PHYSICAL_SECTION
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


open Tod4

/-- Pointwise smoothness of the actual marked finite physical face is enough.
Use a finite-order neighbourhood only for the topological chart; retain infinite
order at the centre where the implicit equation is actually known. -/
theorem ClassificationInput.signed_original_ordinary_generator_chart_at_its_center_from_one_native_finite_spacelike_defining_function
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (ord:p∈H.Hplus) (K:Set M) (ρ:M→ℝ)
    (reg:ContMDiffAt STModel RModel ∞ ρ p)(van:ρ p=0)(read:∀ᶠ w in 𝓝 p,ρ w=0↔w∈K)
    (ker:∀v:TVec p,v≠0→mfderiv STModel RModel ρ p v=0→0<H.g p v v):
    ∃A:OriginalNormalizedSmoothNullLeafRoom H p,∃h:(ℝ×ℝ)→ℝ,
      let Q:=fun y:ℝ×ℝ=>A.toPhysical (h y,(y,0))
      h 0=0 ∧ Q 0=p ∧ ContDiffAt ℝ ∞ h 0 ∧
        (∀ᶠ y in 𝓝 (0:ℝ×ℝ),ContDiffAt ℝ 1 h y ∧ ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel 1 Q y ∧
          Q y∈K ∧ Q y∈H.HplusClosed ∧ A.read (Q y)=(h y,(y,0))) ∧
        (∀ᶠ v in 𝓝 p,v∈K→v∈H.HplusClosed→Q (A.read v).2.1=v):=by
  obtain ⟨A⟩:=H.the_original_ordinary_null_sheet_produces_a_genuine_foliation_room_which_is_smooth_on_fixed_open_neighborhoods_and_reads_the_same_actual_screen_metric p ord
  let C:=fun u:(ℝ×ℝ)×ℝ=>A.toPhysical (u.2,(u.1,0))
  have c0:C 0=p:=A.to_zero
  let i:=fun u:(ℝ×ℝ)×ℝ=>(show OriginalGeneratorTubeParameters from (u.2,(u.1,0)))
  have ins:ContDiff ℝ ∞ i:=contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const)
  have ism(u:(ℝ×ℝ)×ℝ):ContMDiffAt 𝓘(ℝ,(ℝ×ℝ)×ℝ) 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ i u:=contMDiffAt_iff_contDiffAt.mpr ins.contDiffAt
  have first:ContMDiffAt 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel ∞ A.toPhysical (i 0):=A.smooth_to.self_of_nhds
  have cr:ContMDiffAt 𝓘(ℝ,(ℝ×ℝ)×ℝ) STModel ∞ C 0:=first.comp (0:(ℝ×ℝ)×ℝ) (ism 0)
  have jet:=the_time_column_of_a_genuine_joint_spacetime_immersion_is_the_same_physical_velocity_of_its_actual_fixed_label_curve C (0:ℝ×ℝ) 0 (cr.mdifferentiableAt (by simp))
  have fr:=(A.native_face.self_of_nhds).2.2 rfl
  have nn:let v:=mfderiv 𝓘(ℝ,(ℝ×ℝ)×ℝ) STModel C 0 (0,1); v≠0 ∧ H.g (C 0) v v=0:=by
    have k:velocity (fun s:ℝ=>C (0,s)) 0=mfderiv 𝓘(ℝ,(ℝ×ℝ)×ℝ) STModel C (0:(ℝ×ℝ)×ℝ) (0,1):=jet
    exact ⟨fun h=>fr.2.1 (k.trans h),
      (congrArg (fun v:TVec (C 0)=>H.g (C 0) v v) k).symm.trans fr.2.2⟩
  obtain ⟨h,h0,s0,graph⟩:=H.a_true_ambient_finite_section_with_its_spacelike_differential_kernel_cuts_the_actual_nonzero_null_coordinate_curves_in_one_smooth_native_clock_graph C (0:ℝ×ℝ) 0 cr K ρ
    (c0.symm ▸ reg) (c0.symm ▸ van) (c0.symm ▸ read) (c0.symm ▸ ker) nn
  let η:=fun y:ℝ×ℝ=>(y,h y)
  let Z:=fun y:ℝ×ℝ=>(show OriginalGeneratorTubeParameters from (h y,(y,0)))
  let Q:=A.toPhysical ∘ Z
  have hzero:h 0=0:=h0
  have j0:η 0=0:=by change ((0:ℝ×ℝ),h 0)=0;rw [hzero];rfl
  have z0:Z 0=0:=by change (h 0,((0:ℝ×ℝ),(0:ℝ)))=0;rw [hzero];rfl
  have q0:Q 0=p:=by change A.toPhysical (Z 0)=p;rw [z0,A.to_zero]
  have full:∀ᶠ y in 𝓝 (0:ℝ×ℝ),ContDiffAt ℝ 1 h y:=
    (s0.of_le (by simp : (1:WithTop ENat) ≤ ∞)).eventually (by simp)
  have tZ:Tendsto Z (𝓝 0) (𝓝 0):=z0 ▸ (s0.continuousAt.prodMk (continuousAt_id.prodMk continuousAt_const)).tendsto
  have tη:Tendsto η (𝓝 0) (𝓝 0):=j0 ▸ (continuousAt_id.prodMk s0.continuousAt).tendsto
  refine ⟨A,h,hzero,q0,s0,?_,?_⟩
  · filter_upwards [full,tZ.eventually A.smooth_to,tZ.eventually A.native_face,tη.eventually graph] with y hy nat face real
    have zc:ContDiffAt ℝ 1 Z y:=hy.prodMk (contDiffAt_id.prodMk contDiffAt_const)
    have sm:ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel 1 Q y:=(nat.of_le (by simp)).comp y (contMDiffAt_iff_contDiffAt.mpr zc)
    exact ⟨hy,sm,real.mpr rfl,face.2.1.mpr rfl,face.1⟩
  · let U:=fun v:M=>((A.read v).2.1,(A.read v).1)
    have rd:Tendsto A.read (𝓝 p) (𝓝 0):=A.read_center ▸ A.read_regular.continuousAt.tendsto
    have u0:U p=0:=by change ((A.read p).2.1,(A.read p).1)=0;rw [A.read_center];rfl
    have tu:Tendsto U (𝓝 p) (𝓝 0):=u0 ▸ (A.read_regular.continuousAt.snd.fst.prodMk A.read_regular.continuousAt.fst).tendsto
    filter_upwards [rd.eventually A.native_face,A.event_inverse,tu.eventually graph] with v fr back eG
    intro cut null
    have f:(A.read v).2.2=0:=fr.2.1.mp (back.symm ▸ null)
    have pEq:A.read v=((A.read v).1,((A.read v).2.1,(0:ℝ))):=Prod.ext rfl (Prod.ext rfl f)
    have cc:C (U v)=v:=(congrArg A.toPhysical pEq).symm.trans back
    have time:(A.read v).1=h (A.read v).2.1:=eG.mp (show C (U v) ∈K by rw [cc];exact cut)
    have re:A.read v=(h (A.read v).2.1,((A.read v).2.1,(0:ℝ))):=Prod.ext time (Prod.ext rfl f)
    exact (congrArg A.toPhysical re).symm.trans back

private theorem same_ordinary_side_data (H:ClassificationInput (M:=M) (S:=S))
    (u:Bool) (p:M) (hp:p∈(if u then H.Hplus else H.Hminus)) :
    let J:=if u then H else H.horizonTimeReverse
    J.g=H.g ∧ J.HplusClosed=(if u then H.HplusClosed else H.HminusClosed) ∧
      p∈J.Hplus ∧ (p∈H.Hplus ∨ p∈H.Hminus) := by
  cases u
  · refine ⟨rfl,H.horizonTimeReverse_future_horizon,?_,Or.inr hp⟩
    exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ hp.1,H.horizonTimeReverse_chronoFuture.symm ▸ hp.2⟩
  · exact ⟨rfl,rfl,hp,Or.inl hp⟩

private theorem lift_one_physical_ordinary_screen
    [MeasurableSpace M] [BorelSpace M]
    (H J:ClassificationInput (M:=M) (S:=S)) (Γ:Set (ActualS1OriginalLabel H))
    (l:ActualS1OriginalLabel H) (upper:Bool)
    (ord:l.point∈(if upper then H.Hplus else H.Hminus))
    (K:Set M) (A:OriginalNormalizedSmoothNullLeafRoom J l.point) (b:(ℝ×ℝ)→ℝ)
    (comp:∀ᶠ w in 𝓝 l,w∈Γ ↔ w.point∈K∩(H.HplusClosed∪H.HminusClosed)):
    let Q:=fun y:ℝ×ℝ=>A.toPhysical (b y,(y,0))
    let face:=if upper then H.HplusClosed else H.HminusClosed
    Q 0=l.point →
    (∀ᶠ y in 𝓝 (0:ℝ×ℝ),ContDiffAt ℝ 1 b y ∧ ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel 1 Q y ∧
        Q y∈K ∧ Q y∈face ∧ A.read (Q y)=(b y,(y,0))) →
    (∀ᶠ v in 𝓝 l.point,v∈K→v∈face→Q (A.read v).2.1=v) →
    ∃(U:Set (ℝ×ℝ))(N:Set Γ),IsOpen U ∧ IsOpen N ∧ (∃w:N,w.val.val=l) ∧
      ∃(i:U≃ₜN)(y₀:U),y₀.val=0 ∧ (i y₀).val.val=l ∧
        (∀y:U,(A.read (i y).val.val.point).2.1=y.val) ∧
        (∀ᶠ y:U in 𝓝 y₀,(i y).val.val.point=A.toPhysical (b y.val,(y.val,0))) := by
  classical
  intro Q face q0 rm inv
  let p:=l.point
  let π:=@OriginalExteriorSideGerm.point M _ (originalExteriorSideLabels H.outside)
  have one:l.point∈H.Hplus ∨ l.point∈H.Hminus := (same_ordinary_side_data H upper l.point ord).2.2.2
  let R:=fun x:M=>(A.read x).2.1
  obtain ⟨W,V,wo,wp,_,_,_,cl,lo,ll,uv,back,_⟩:=H.each_genuine_original_ordinary_horizon_label_has_an_actual_single_projection_window_whose_closed_physical_side_agrees_with_the_entire_original_exterior_closure_near_the_point l one
  have parts:=H.near_each_actual_ordinary_horizon_label_the_union_of_the_two_closed_horizons_is_the_one_genuine_selected_sheet_and_every_such_point_is_in_the_true_exterior_closure p upper ord
  let Edge:=K∩closure V∩(H.HplusClosed∪H.HminusClosed)
  have qz:Q 0=p:=q0
  have qs:Tendsto Q (𝓝 0) (𝓝 p):=by simpa only [qz] using (show ContinuousAt Q 0 from rm.self_of_nhds.2.1.continuousAt).tendsto
  have sou:∀ᶠ y in 𝓝 (0:ℝ×ℝ),ContinuousAt Q y ∧ Q y∈Edge ∧ R (Q y)=y:=by
    filter_upwards [rm,qs.eventually parts,qs.eventually cl] with y q f s
    have m:Q y∈face:=q.2.2.2.1
    exact ⟨q.2.1.continuousAt,⟨⟨q.2.2.1,s.mpr (f.2.1 m)⟩,f.2.2.mpr m⟩,congrArg (fun z:OriginalGeneratorTubeParameters=>z.2.1) q.2.2.2.2⟩
  have tar:∀ᶠ x in 𝓝 (Q 0),ContinuousAt R x ∧ (x∈Edge→Q (R x)=x):=by
    rw [qz];filter_upwards [A.smooth_read,inv,parts] with x rs ix part
    exact ⟨rs.continuousAt.snd.fst,fun here=>ix here.1.1 (part.2.2.mp here.2)⟩
  obtain ⟨U,C,uo,_,co,cp,fwd,fp,rp⟩:=actual_mutually_inverse_physical_screen_germs_give_an_honest_homeomorphism_onto_a_relatively_open_neighborhood_in_the_original_cut_horizon_intersection Edge 0 Q R sou.self_of_nhds.2.2 sou.self_of_nhds.2.1 sou tar
  let Z:=π ⁻¹' (K∩(H.HplusClosed∪H.HminusClosed))
  have re(y:U):R (fwd y).val.val=y.val:=by
    have a:=rp (fwd y)
    rw [fwd.symm_apply_apply] at a;exact a.symm
  obtain ⟨U',C',oU,oC,⟨x,cx⟩,iso,u,d⟩:=an_open_angle_chart_of_a_physical_section_edge_lifts_to_the_actual_selected_separated_label_through_the_persistent_true_side_and_preserves_both_physical_foot_readings π l V W K H.HplusClosed H.HminusClosed _ wo wp lo ll uv back R R ⟨U,C,uo,co,⟨⟨⟨Q 0,sou.self_of_nhds.2.1⟩,cp⟩,qz⟩,fwd,fun y _=>re y,fun y _=>re y⟩
  have both(y:U'):R (π (iso y).val.val)=y.val:=by
    have loc:(π (iso y).val.val)∈K∩(H.HplusClosed∪H.HminusClosed):=(iso y).val.property
    exact loc.2.elim (fun h=>u y h) (fun h=>d y h)
  obtain ⟨U₁,C₁,o₁,o₂,atL,i,pos,_⟩:=the_angle_chart_of_the_extended_local_graph_transfers_to_the_actual_distinguished_separated_edge_from_equality_of_set_germs_at_its_original_label_without_identifying_the_two_global_sets Z Γ l (comp.mono (fun _ a=>a.symm)) Set.univ Set.univ (R ∘ π) (R ∘ π) U' C' oU oC x cx iso (fun y _=>both y) (fun y _=>both y)
  obtain ⟨w,hw⟩:=atL
  let y₀:=i.symm w
  have il:(i y₀).val.val=l:=by rw [show i y₀=w from i.apply_symm_apply w];exact hw
  have re(y:U₁):R (π (i y).val.val)=y.val:=pos y (Set.mem_univ _)
  have at0:y₀.val=0:=by
    rw [←re y₀,il];change (A.read p).2.1=0;exact congrArg (fun a:OriginalGeneratorTubeParameters=>a.2.1) A.read_center
  have pc:Continuous π:=OriginalExteriorSideGerm.point_continuous
  let L:=fun y:U₁=>(i y).val.val
  have lc:Continuous L:=continuous_subtype_val.comp (continuous_subtype_val.comp i.continuous)
  have lt:Tendsto L (𝓝 y₀) (𝓝 l):=il ▸ lc.continuousAt.tendsto
  have pt:Tendsto (π ∘ L) (𝓝 y₀) (𝓝 p):=(pc.tendsto l).comp lt
  refine ⟨U₁,C₁,o₁,o₂,⟨w,hw⟩,i,y₀,at0,il,re,?_⟩
  filter_upwards [lt.eventually comp,pt.eventually parts,pt.eventually inv] with y g parts h
  have inΓ:L y∈Γ:=(i y).val.property
  obtain ⟨memK,edge⟩:=g.mp inΓ
  have k:=h memK (parts.2.2.mp edge)
  change π (L y)=Q y.val
  have rd:R (π (L y))=y.val:=re y
  exact k.symm.trans (congrArg Q rd)

private abbrev ActualSeatOrdinaryEdge (H:ClassificationInput (M:=M) (S:=S)) (G:Set H.outside) :=
  closure (actualS1OriginalInteriorLabels H G) ∩ {l | l.point ∉ H.outside}

/-- Both time orientations, the actual labelled edge rather than an ambient level set, and its very own finite defining function. -/
theorem ClassificationInput.every_ordinary_label_of_the_actual_whole_distinguished_finite_edge_gets_a_native_smooth_centered_generator_screen_from_its_own_marked_spacelike_germ
    [MeasurableSpace M][BorelSpace M]
    (H:ClassificationInput (M:=M) (S:=S)) (G:Set H.outside)(Gc:IsClosed G)(Pc:IsPreconnected G)
    (Nc:G.Nonempty)(marks:ActualS1CompleteMarkedMixedFiniteEdge H G)
    (l:ActualSeatOrdinaryEdge H G)(upper:Bool)
    (ord:l.val.point∈(if upper then H.Hplus else H.Hminus)) :
      ∃ A : OriginalNormalizedSmoothNullLeafRoom (if upper then H else H.horizonTimeReverse) l.val.point,
      ∃ (U:Set (ℝ×ℝ)) (N:Set (ActualSeatOrdinaryEdge H G)),
        IsOpen U ∧ IsOpen N ∧ (∃w:N,w.val=l) ∧
        ∃(i:U≃ₜN)(y₀:U)(b:(ℝ×ℝ)→ℝ),y₀.val=0 ∧ (i y₀).val=l ∧ b 0=0 ∧ ContDiffAt ℝ ∞ b 0 ∧
          (∀ᶠ y in 𝓝 (0:ℝ×ℝ),ContDiffAt ℝ 1 b y) ∧
          (∀y:U,(A.read (i y).val.val.point).2.1=y.val) ∧
          (∀ᶠ y:U in 𝓝 y₀,(i y).val.val.point=A.toPhysical (b y.val,(y.val,0))):=by
  classical
  let Ed:=ActualSeatOrdinaryEdge H G
  let J:=if upper then H else H.horizonTimeReverse
  let mark := l
  let l:=mark.val
  let p:=l.point
  let face:=if upper then H.HplusClosed else H.HminusClosed
  let π:=@OriginalExteriorSideGerm.point M _ (originalExteriorSideLabels H.outside)
  obtain ⟨_,_,_,raw⟩:=marks
  obtain ⟨t,y,D,V₀,U₀,_,_,g₀,o₀,p₀,_,old,_⟩:=raw mark
  let K:Set M:={w|∃u:SpaceModel,(D.height u,u)∈D.F.source ∧ D.F (D.height u,u)=(extChartAt STModel D.m) w}
  have comp:=H.other_end_actual_the_original_finite_section_edge_germ_equals_the_own_smooth_physical_trace_on_the_two_closed_horizons_at_each_real_marked_label G Gc Pc Nc l mark.property.1 mark.property.2 t y D V₀ U₀ g₀ o₀ p₀ old
  obtain ⟨gs,cls,ord',one⟩:=same_ordinary_side_data H upper p ord
  have ker:∀v:TVec p,v≠0→mfderiv STModel RModel D.rho p v=0→0<J.g p v v:=by
    rw [gs]
    exact D.tangent_positive
  obtain ⟨A,b,b0,q0,smooth0,rm,inv⟩:=J.signed_original_ordinary_generator_chart_at_its_center_from_one_native_finite_spacelike_defining_function p ord' K D.rho D.rho_smooth D.rho_zero D.zero_germ ker
  have transfer (v:M) : v∈J.HplusClosed ↔ v∈face := by rw [cls]
  let Q := fun y:ℝ×ℝ=>A.toPhysical (b y,(y,0))
  have rm' : ∀ᶠ y in 𝓝 (0:ℝ×ℝ), ContDiffAt ℝ 1 b y ∧ ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel 1 Q y ∧
      Q y∈K ∧ Q y∈face ∧ A.read (Q y)=(b y,(y,0)) := rm.mono (fun y a=>⟨a.1,a.2.1,a.2.2.1,(transfer _).mp a.2.2.2.1,a.2.2.2.2⟩)
  have inv' := inv.mono (fun v a (k:v∈K) (oface:v∈face)=>a k ((transfer v).mpr oface))
  obtain ⟨U,N,uo,no,atL,i,y₀,at0,il,re,wr⟩:=lift_one_physical_ordinary_screen H J Ed l upper ord K A b comp q0 rm' inv'
  obtain ⟨w,hw⟩:=atL
  exact ⟨A,U,N,uo,no,⟨w,Subtype.ext hw⟩,i,y₀,b,at0,Subtype.ext il,b0,smooth0,rm.mono (fun _ a=>a.1),re,wr⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_ordinary_label_of_the_actual_whole_distinguished_finite_edge_gets_a_native_smooth_centered_generator_screen_from_its_own_marked_spacelike_germ
