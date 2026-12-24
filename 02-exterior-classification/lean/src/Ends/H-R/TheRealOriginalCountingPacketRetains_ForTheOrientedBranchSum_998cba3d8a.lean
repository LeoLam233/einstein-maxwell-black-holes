import C30RSeatEndsOriginalSourceRosterAtTheTrueCore
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Once the actual original event map extends to its OWN separated edge,
the true zero-time map and its moving-angle factor determine a whole
counting packet, compact shelves included. The time-zero spacetime event
need not lie on the rim of the section. -/
theorem the_actual_material_reference_and_the_same_closed_recut_produce_one_original_counting_packet_with_the_exact_original_radius_height_source_and_stationary_projection
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(δ a:ℝ)(ap:0<a)(ad:a≤δ)
    (P:StationaryFlow ↥c.val)(pc:Continuous (fun z:ℝ×↥c.val=>P.eval z.1 z.2))
    (u:ℝ×↥c.val→ℝ)(times:∀r∈Ioo 0 a,Continuous (fun y:↥c.val=>u (r,y)))
    (i:↥(Ioo (0:ℝ) δ)×↥c.val→H.actualOutsideOpen)
    (native:IsLocalHomeomorph (fun z=>H.actualOrbitProjection (i z)))
    (G:ℝ×↥c.val→M)(closed:ContinuousOn G (Ico 0 a ×ˢ univ))
    (edge:∀y:↥c.val,G (0,y)=y.val.val.point)
    (value:∀r:↥(Ioo (0:ℝ) δ),r.val<a→∀y:↥c.val,
      G (r.val,y)∈(Subtype.val:H.outside→M) '' R.sectionSet ∧
      G (r.val,y)=H.flow.eval (u (r.val,y)) (i (r,P.eval (-(u (r.val,y))) y)).val)
    (cover:∀y:↥c.val,∀v>0,∀ᶠ k:ActualS1OriginalLabel H in 𝓝 y.val.val,
      ∀p:H.outside,k.point=p.val→p∈R.sectionSet→∃r∈Ioo 0 a,r<v ∧ ∃z:↥c.val,G (r,z)=p.val):
    ∃D:PhysicalReferenceForOneOriginalMark R c,D.a=δ ∧ D.use=a ∧ D.P=P ∧ D.h=u ∧
      (∀ (r:↥(Ioo (0:ℝ) D.a)) (ρ:↥(Ioo (0:ℝ) δ)),r.val=ρ.val→∀y:↥c.val,
        D.b (r,y)=H.actualOrbitProjection (i (ρ,y))) ∧
      (∀ z:↥(Ioo (0:ℝ) D.a)×↥c.val,z.1.val<a→(D.g z).val=G (z.1.val,z.2)):=by
  classical
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  letI :T2Space (OrbitSpace H.flow H.outside):=H.actualOutsideOrbitT2
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  obtain ⟨l,cl⟩:=c.property
  let C:=↥c.val
  letI :CompactSpace C:=isCompact_iff_compactSpace.mp (cl ▸ (parts.2.1 l).2.1)
  let X:=↥(Ioo (0:ℝ) δ)×C
  let pick:ℝ→↥(Ioo (0:ℝ) δ):=fun r=>if p:r∈Ioo 0 a then ⟨r,p.1,p.2.trans_le ad⟩ else ⟨a/2,half_pos ap,(half_lt_self ap).trans_le ad⟩
  have px(r:ℝ)(rr:r∈Ioo 0 a):(pick r).val=r:=by simp only [pick,dif_pos rr]
  have ok(r:ℝ):(pick r).val<a:=by
    by_cases p:r∈Ioo 0 a
    · rw [px r p];exact p.2
    · simp only [pick,dif_neg p];exact half_lt_self ap
  let f:=fun z:ℝ×C=>(value (pick z.1) (ok _) z.2).1.choose
  have fs(z:ℝ×C):f z∈R.sectionSet:=(value (pick z.1) (ok _) z.2).1.choose_spec.1
  have fr(z:ℝ×C):(f z).val=G ((pick z.1).val,z.2):=(value (pick z.1) (ok _) z.2).1.choose_spec.2
  let Xcut:=fun z:ℝ×C=>(⟨f z,fs z⟩:R.sectionSet)
  let Xref:=fun z:ℝ×C=>i (pick z.1,z.2)
  let b:=fun z:X=>H.actualOrbitProjection (i z)
  let B:=fun z:ℝ×C=>H.actualOrbitProjection (Xref z)
  have honest(r:ℝ)(rp:0<r)(ra:r<a)(y:C):(Xcut (r,y)).val.val=G (r,y):=by
    simpa only [Xcut,px r ⟨rp,ra⟩] using fr (r,y)
  have gr(r:ℝ)(rr:r∈Ioo 0 a)(y:C):
      H.actualOrbitProjection (Xcut (r,y)).val=B (r,P.eval (-(u (r,y))) y):=by
    have read: H.flow.eval (u (r,y)) (Xref (r,P.eval (-(u (r,y))) y)).val=(Xcut (r,y)).val.val:=by
      rw [honest r rr.1 rr.2]
      have eq:=(value (pick r) (ok r) y).2
      rw [px r rr] at eq
      exact eq.symm
    exact (Quotient.sound (show (orbitSetoid H.flow H.outside).r (Xref (r,P.eval (-(u (r,y))) y)) (Xcut (r,y)).val from ⟨u (r,y),read⟩)).symm
  have near(y:C):ContinuousWithinAt G (Ici (0:ℝ)×ˢ(univ:Set C)) (0,y):=by
    let D:=Ici (0:ℝ)×ˢ(univ:Set C)
    have small:Ico (0:ℝ) a×ˢ(univ:Set C)∈𝓝[D] (0,y):=by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (continuous_fst.tendsto (0,y) |>.eventually (Iio_mem_nhds ap))] with z hd ha
      exact ⟨⟨hd.1,ha⟩,hd.2⟩
    exact (closed _ ⟨⟨le_rfl,ap⟩,mem_univ _⟩).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr small))
  have bc:Continuous b:=native.continuous
  have cont:ContinuousOn B (Ioo 0 a×ˢ(univ:Set C)):=by
    rw [continuousOn_iff_continuous_restrict]
    let D:=Ioo (0:ℝ) a×ˢ(univ:Set C)
    let rad:=fun z:↥D=>(⟨z.val.1,z.property.1.1,z.property.1.2.trans_le ad⟩:Ioo (0:ℝ) δ)
    have rc:Continuous rad:=(continuous_fst.comp continuous_subtype_val).subtype_mk _
    apply (bc.comp (rc.prodMk (continuous_snd.comp continuous_subtype_val))).congr
    intro z
    exact congrArg (fun x:↥(Ioo (0:ℝ) δ)=>b (x,z.val.2)) (Subtype.ext (px z.val.1 z.property.1).symm)
  obtain ⟨escape,shelves⟩:=actual_positive_section_reconstruction_alone_produces_escape_of_the_entire_stationary_reference_and_compact_local_inverse_fibres_past_every_true_working_rim R a ap (fun y:C=>y.val) Xcut G edge near honest P pc Xref u times gr cont
  refine ⟨⟨δ,a,ap,ad,P,u,fun z=>f (z.1.val,z.2),b,?_,?_,bc,?_,?_,?_⟩,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro z sz
    have rr:z.1.val∈Ioo 0 a:=⟨z.1.property.1,sz⟩
    have fixed:pick z.1.val=z.1:=Subtype.ext (px _ rr)
    refine ⟨fs _,?_⟩
    exact (gr _ rr z.2).trans (congrArg (fun x:↥(Ioo (0:ℝ) δ)=>b (x,P.eval (-(u (z.1.val,z.2))) z.2)) fixed)
  · intro y v vp
    filter_upwards [cover y v vp] with k seen
    intro p kp ps
    obtain ⟨r,rr,rv,z,hit⟩:=seen p kp ps
    exact ⟨(⟨r,rr.1,rr.2.trans_le ad⟩,z),rv,rr.2,Subtype.ext ((honest r rr.1 rr.2 z).trans hit)⟩
  · intro x
    obtain ⟨E,xe,eq⟩:=native x
    have ex : b x=E x := congrFun eq x
    exact ⟨E,xe,ex.symm ▸ E.map_source xe,fun y=>congrFun eq.symm y⟩
  · intro K kc
    obtain ⟨v,vp,va,no⟩:=escape K kc
    refine ⟨v,⟨vp,va⟩,?_⟩
    intro r rr y hit
    have fix:pick r.val=r:=Subtype.ext (px _ ⟨r.property.1,rr.trans va⟩)
    apply no r.val r.property.1 rr y
    change b (pick r.val,y)∈K
    rwa [fix]
  · intro r ra K kc away
    have rr:r.val∈Ioo 0 a:=⟨r.property.1,ra⟩
    have re:pick r.val=r:=Subtype.ext (px _ rr)
    have no(y:C):B (r.val,y)∉K:=by change b (pick r.val,y)∉K;rw [re];exact away y
    have compact:=shelves r.val rr K kc no
    have same : {z:ℝ×C | ∃ x : ↥(Ioo (0:ℝ) δ), z.1=x.val ∧ x.val<r.val ∧ b (x,z.2)∈K}
          = {z:ℝ×C | z.1∈Ioo 0 r.val ∧ B z∈K} :=by
      ext z
      constructor
      · rintro ⟨x,eq,xr,mem⟩
        have w:z.1∈Ioo (0:ℝ) r.val:=⟨eq.symm ▸ x.property.1,eq.symm ▸ xr⟩
        have fix:pick z.1=x:=Subtype.ext ((px z.1 ⟨w.1,w.2.trans ra⟩).trans eq)
        exact ⟨w,show b (pick z.1,z.2)∈K by rwa [fix]⟩
      · rintro ⟨w,hit⟩
        have fix:(pick z.1).val=z.1:=px _ ⟨w.1,w.2.trans ra⟩
        exact ⟨pick z.1,fix.symm,fix.symm ▸ w.2,hit⟩
    exact (congrArg IsCompact same).mpr compact
  · intro r ρ eq y
    obtain rfl := (Subtype.ext eq : r=ρ)
    rfl
  · intro z zr
    exact honest z.1.val z.1.property.1 zr z.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_material_reference_and_the_same_closed_recut_produce_one_original_counting_packet_with_the_exact_original_radius_height_source_and_stationary_projection
