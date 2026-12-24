import C30RSeatEndsEveryPartlyMissingComponentOfTheActualOriginalProperDegreeSectionHasOneUniformPositiveWidthAndAUniqueContinuousMaterialHeightOverItsEntireTrueAngularBodyExhaustingAllSeparatedCutLabelsR2
import C30RSeatEndsTheTrueOrdinaryAxisAndTheActualDoubleCentreProduceOneInjectiveSignedComponentSourceWithItsOwnSelectedPhysicalClosedRecutAtUniformDepthR4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => (ℝ×ℝ)


/-- A graph written using the actual orbit-log counterrotation, locally
one-to-one on the open inward side of a neighbourhood of its finite label.
The time itself need not extend to the edge. -/
def OriginalLocallyInjectivePositiveMaterialSectionAt
 (H:ClassificationInput (M:=M) (S:=S))(S₁:Set H.outside){C:Type*}[TopologicalSpace C]
 (P:StationaryFlow C)(G:Ω×C→M)(y:C):Prop:=
 ∃(t:ℝ×C→ℝ)(Y:ℝ×C→M),
  (∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→
    Y z=H.flow.eval (t z) (G ((z.1,z.1),P.eval (-(t z)) z.2)) ∧
    Y z∈(Subtype.val:H.outside→M) '' S₁) ∧
  ∃N∈𝓝 ((0:ℝ),y),(N∩(Ioi (0:ℝ)×ˢ(univ:Set C))).InjOn Y

theorem an_actual_original_local_injective_material_section_patch_keeps_its_positive_source_injectivity_under_a_two_sided_read_of_the_original_label
 (H:ClassificationInput (M:=M) (S:=S))(S₁:Set H.outside)
 {C K:Type*}[TopologicalSpace C][TopologicalSpace K]
 (P:StationaryFlow C)(G:Ω×C→M)(y:C)(u:K)(enc:C→K)(lbl:K→C)
 (eq:enc y=u)(ct:ContinuousAt enc y)(left:∀ᶠ z in 𝓝 y,lbl (enc z)=z)
 (t:ℝ×K→ℝ)(Y:ℝ×K→M)
 (read:∀ᶠ z:ℝ×K in 𝓝 (0,u),0<z.1→
    Y z=H.flow.eval (t z) (G ((z.1,z.1),P.eval (-(t z)) (lbl z.2))) ∧
    Y z∈(Subtype.val:H.outside→M) '' S₁)
 (inj:∃N∈𝓝 ((0:ℝ),u),(N∩(Ioi (0:ℝ)×ˢ(univ:Set K))).InjOn Y):
 OriginalLocallyInjectivePositiveMaterialSectionAt H S₁ P G y:=by
 let a:=fun z:ℝ×C=>(z.1,enc z.2)
 have dest:Tendsto enc (𝓝 y) (𝓝 u):=eq ▸ ct.tendsto
 have go:Tendsto a (𝓝 ((0:ℝ),y)) (𝓝 ((0:ℝ),u)):=continuous_fst.continuousAt.tendsto.prodMk_nhds (dest.comp continuous_snd.continuousAt.tendsto)
 have sides:∀ᶠ z:ℝ×C in 𝓝 (0,y),lbl (enc z.2)=z.2:=(continuous_snd.tendsto ((0:ℝ),y)).eventually (p:=fun k:C=>lbl (enc k)=k) left
 refine ⟨t∘a,Y∘a,?_,?_⟩
 · filter_upwards [go.eventually read,sides] with z h same
   intro rp
   obtain ⟨h₁,h₂⟩:=h rp
   change Y (a z)=H.flow.eval (t (a z)) (G ((z.1,z.1),P.eval (-(t (a z))) z.2)) ∧ _
   exact ⟨by simpa only [a, same] using h₁,h₂⟩
 · obtain ⟨N,nn,ni⟩:=inj
   let U:Set (ℝ×C):=a ⁻¹' N ∩ {z|lbl (enc z.2)=z.2}
   have hh:U∈𝓝 ((0:ℝ),y):=inter_mem (go nn) sides
   refine ⟨U,hh,?_⟩
   intro z hz w hw same
   have hzw:a z=a w:=ni ⟨hz.1.1,hz.2.1,mem_univ _⟩ ⟨hw.1.1,hw.2.1,mem_univ _⟩ same
   exact Prod.ext (congrArg (fun a₀:ℝ×K=>a₀.1) hzw) (hz.1.2.symm.trans ((congrArg (fun x:ℝ×K=>lbl x.2) hzw).trans hw.1.2))

theorem the_unbounded_true_stationary_cut_height_and_its_real_marked_positive_injective_patches_make_the_same_full_component_material_source_one_to_one_at_a_uniform_deep_width
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (c:edgeComponents R.sectionSet)[LocallyConnectedSpace ↥c.val]
 (P:StationaryFlow ↥c.val)(G:Ω×↥c.val→M)(a:ℝ)(ap:0<a)
 (t:ℝ×↥c.val→ℝ)(g:ℝ×↥c.val→M)(gc:ContinuousOn g (Ico 0 a×ˢuniv))
 (edge:∀y,g (0,y)=y.val.val.point)
 (vals:∀z∈Ioo 0 a×ˢuniv,g z=H.flow.eval (t z) (G ((z.1,z.1),P.eval (-(t z)) z.2)) ∧
   g z∈(Subtype.val:H.outside→M) '' R.sectionSet ∧
   ∀s:ℝ,H.flow.eval s (G ((z.1,z.1),P.eval (-s) z.2))∈closure ((Subtype.val:H.outside→M) '' R.sectionSet)↔s=t z)
 (cov:∀y:↥c.val,∀N∈𝓝 y,∀v>0,∀ᶠ l:ActualS1OriginalLabel H in 𝓝 y.val.val,
    ∀q:H.outside,l.point=q.val→q∈R.sectionSet→∃r∈Ioo (0:ℝ) (min a v),∃z∈N,g (r,z)=q.val)
 (src:∀y,OriginalLocallyInjectivePositiveMaterialSectionAt H R.sectionSet P G y):
 ∃δ∈Ioo (0:ℝ) a,(Ioo (0:ℝ) δ ×ˢ(univ:Set ↥c.val)).InjOn g:=by
 classical
 have rd (y:↥c.val)(N:Set ↥c.val)(ny:N∈𝓝 y)(v:ℝ)(vp:0<v):∀ᶠ l:ActualS1OriginalLabel H in 𝓝 y.val.val,
    ∀p:H.outside,l.point=p.val→p∈R.sectionSet→∃r∈Ioo (0:ℝ) a,r<v ∧ ∃z∈N,g (r,z)=p.val:=by
   filter_upwards [cov y N ny v vp] with l hit
   intro p eq ps
   obtain ⟨r,rr,z,zn,re⟩:=hit p eq ps
   exact ⟨r,⟨rr.1,rr.2.trans_le (min_le_left _ _)⟩,rr.2.trans_le (min_le_right _ _),z,zn,re⟩
 have contact:=angularly_local_exhaustion_of_the_original_marked_section_gives_the_true_positive_source_contact_at_every_finite_label R (fun x:↥c.val=>x.val) a g rd
 apply the_true_selected_half_rooms_of_the_actual_section_give_one_uniform_globally_injective_deep_source_even_when_different_finite_labels_have_the_same_spacetime_point R c a ap g gc edge _ _ contact
 · intro z hz
   obtain ⟨p,ps,hp⟩:=(vals z hz).2.1
   exact ⟨⟨p,ps⟩,hp.symm⟩
 · intro y
   obtain ⟨v,Y,hit,N,nn,inj⟩:=src y
   let U:=N ∩ {z:ℝ×↥c.val|0<z.1→Y z=H.flow.eval (v z) (G ((z.1,z.1),P.eval (-(v z)) z.2)) ∧ Y z∈(Subtype.val:H.outside→M) '' R.sectionSet}
   refine ⟨U,inter_mem nn hit,?_⟩
   have eq{z:ℝ×↥c.val}(hz:z∈U∩(Ioo 0 a×ˢuniv)):Y z=g z:=by
     obtain ⟨st,tr⟩:=hz.1.2 hz.2.1.1
     obtain ⟨act,_,unique⟩:=vals z hz.2
     have tm:v z=t z:=(unique (v z)).mp (st ▸ subset_closure tr)
     exact (st.trans (congrArg (fun s:ℝ=>H.flow.eval s (G ((z.1,z.1),P.eval (-s) z.2))) tm)).trans act.symm
   intro z hz w hw same
   exact inj ⟨hz.1.1,hz.2.1.1,mem_univ _⟩ ⟨hw.1.1,hw.2.1.1,mem_univ _⟩ ((eq hz).trans (same.trans (eq hw).symm))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_actual_original_local_injective_material_section_patch_keeps_its_positive_source_injectivity_under_a_two_sided_read_of_the_original_label
#print axioms EMClassification.C30RSeatEnds.the_unbounded_true_stationary_cut_height_and_its_real_marked_positive_injective_patches_make_the_same_full_component_material_source_one_to_one_at_a_uniform_deep_width
