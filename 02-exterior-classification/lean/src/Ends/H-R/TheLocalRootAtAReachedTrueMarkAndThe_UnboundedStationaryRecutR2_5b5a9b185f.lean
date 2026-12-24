import C30RSeatEndsTheEntireBalancedReferenceOfThePartlyMissingOriginalComponentRetainsItsTwoObservedPhysicalMiddleNormalsAndTheSameOldOrdinaryArmGraphs
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
local notation "Ω" => (ℝ×ℝ)

/-- Exhaustion in the separated physical label space, over the WHOLE
angular surface. Distinct labels over one event need not coincide. -/
def OriginalSelectedBalancedSectionGraphAt
 (H:ClassificationInput (M:=M) (S:=S))(S₁:Set H.outside){C:Type*}[TopologicalSpace C]
 (F:StationaryFlow C)(G:Ω×C→M)(y:C)(p:ActualS1OriginalLabel H):Prop:=
 ∃(time:ℝ×C→ℝ)(Y:ℝ×C→M),Y (0,y)=p.point ∧ ContinuousAt Y (0,y) ∧
  (∀ᶠ z:ℝ×C in 𝓝 ((0:ℝ),y),0<z.1→ContinuousAt time z ∧
    Y z=H.flow.eval (time z) (G ((z.1,z.1),F.eval (-(time z)) z.2)) ∧ ∃q:H.outside,q.val=Y z ∧ q∈S₁) ∧
  ∀N∈𝓝 y,∀b>0,∀ᶠ l:ActualS1OriginalLabel H in 𝓝 p,∀q:H.outside,l.point=q.val→q∈S₁→
    ∃r∈Ioo (0:ℝ) b,∃i∈N,Y (r,i)=q.val

theorem the_old_ordinary_arm_graph_already_exhausts_the_true_chosen_separated_label_at_that_same_whole_surface_angle
 (H:ClassificationInput (M:=M) (S:=S))(S₁:Set H.outside){C:Type*}[TopologicalSpace C]
 (F:StationaryFlow C)(G:Ω×C→M)(y:C)(p:ActualS1OriginalLabel H)
 (given:OriginalPositiveOldSectionGraphAt H S₁ F G y p.point):OriginalSelectedBalancedSectionGraphAt H S₁ F G y p:=by
 obtain ⟨t,Y,at0,ct,pos,bulk⟩:=given
 refine ⟨t,Y,at0,ct,pos,?_⟩
 intro N near b bp
 filter_upwards [(OriginalExteriorSideGerm.point_continuous.tendsto p).eventually (bulk N near b bp)] with l hit
 intro q eq inc
 obtain ⟨r,hr,m,hm,hz⟩:=hit q eq.symm inc
 exact ⟨r,hr,m,hm,hz.trans eq⟩

theorem a_reached_selected_local_graph_with_its_true_material_orbit_formula_at_all_log_heights_is_exhaustive_in_the_actual_full_angle_not_only_the_open_reached_coordinate
 (H:ClassificationInput (M:=M) (S:=S))(S₁:Set H.outside){C:Type*}[TopologicalSpace C]
 (F:StationaryFlow C)(G:Ω×C→M)(W:Set C)(wo:IsOpen W)(p:ActualS1OriginalLabel H)(y:↥W)
 (κ a:ℝ)(ap:0<a)(V:Set ↥W)(vo:IsOpen V)(yv:y∈V)(T:ℝ×↥W→ℝ)(J:ℝ→ℝ→↥W→M)
 (tc:ContinuousOn T (Ioo 0 a×ˢV))
 (lim:Tendsto (fun z:ℝ×↥W=>J z.1 (T z) z.2) (𝓝[Ioi (0:ℝ)×ˢuniv] (0,y)) (𝓝 p.point))
 (cut:∀z∈Ioo 0 a×ˢV,J z.1 (T z) z.2∈(Subtype.val:H.outside→M) '' S₁)
 (read:∀ᶠ z:ℝ×↥W in 𝓝 (0,y),0<z.1→∀t:ℝ,J z.1 t z.2=H.flow.eval (t/κ) (G ((z.1,z.1),F.eval (-(t/κ)) z.2.val)))
 (bulk:∀N∈𝓝 y,∀b>0,∀ᶠ l:ActualS1OriginalLabel H in 𝓝 p,∀q:H.outside,l.point=q.val→q∈S₁→
    ∃r∈Ioo (0:ℝ) a,r<b ∧ ∃m∈V∩N,J r (T (r,m)) m=q.val):
 OriginalSelectedBalancedSectionGraphAt H S₁ F G y.val p:=by
 classical
 let plus:=Ioi (0:ℝ)×ˢ(univ:Set ↥W)
 let Y:=fun z:ℝ×↥W=>if 0<z.1 then J z.1 (T z) z.2 else p.point
 have y0:Y (0,y)=p.point:=if_neg (lt_irrefl _)
 have yc:ContinuousAt Y (0,y):=by
   rw [ContinuousAt,y0]
   have split : 𝓝 ((0:ℝ),y)=𝓝[plus] ((0:ℝ),y) ⊔ 𝓝[plusᶜ] ((0:ℝ),y):=by rw [←nhdsWithin_union,union_compl_self,nhdsWithin_univ]
   rw [split,tendsto_sup]
   constructor
   · apply lim.congr'
     filter_upwards [self_mem_nhdsWithin] with z hz
     exact (if_pos hz.1).symm
   · apply tendsto_const_nhds.congr'
     filter_upwards [self_mem_nhdsWithin] with z hz
     have nz:¬0<z.1:=fun h=>hz ⟨h,mem_univ _⟩
     exact (if_neg nz).symm
 let lift:=fun z:ℝ×C=>(z.1,originalMaterialOpenLift id W y z.2)
 have re(c:C)(h:c∈W):originalMaterialOpenLift id W y c=⟨c,h⟩:=originalMaterialOpenLift_val id W y c h
 have cont(z:ℝ×C)(h:z.2∈W):ContinuousAt lift z:=by
   have co:ContinuousAt (originalMaterialOpenLift id W y) z.2:=by
     change Tendsto _ _ (𝓝 (originalMaterialOpenLift id W y z.2))
     rw [re z.2 h];exact originalMaterialOpenLift_tendsto id continuous_id W wo y z.2 h
   exact continuousAt_fst.prodMk (co.comp (f:=Prod.snd) continuousAt_snd)
 have cz:lift (0,y.val)=(0,y):=Prod.ext rfl (re y.val y.property)
 have fwd:Tendsto lift (𝓝 (0,y.val)) (𝓝 (0,y)):=by simpa only [cz] using (cont (0,y.val) y.property).tendsto
 let time:=fun z:ℝ×C=>T (lift z)/κ
 refine ⟨time,Y∘lift,?_,?_,?_,?_⟩
 · change Y (lift (0,y.val))=p.point;rw [cz,y0]
 · apply ContinuousAt.comp (g:=Y) (f:=lift) _ (cont _ y.property)
   rwa [cz]
 · have vn:∀ᶠ z:ℝ×↥W in 𝓝 ((0:ℝ),y),z.2∈V:=(continuous_snd.tendsto _).eventually (vo.mem_nhds yv)
   have small:∀ᶠ z:ℝ×C in 𝓝 ((0:ℝ),y.val),z.1<a:=(continuous_fst.tendsto _).eventually (Iio_mem_nhds ap)
   have wn:∀ᶠ z:ℝ×C in 𝓝 ((0:ℝ),y.val),z.2∈W:=(continuous_snd.tendsto _).eventually (wo.mem_nhds y.property)
   filter_upwards [small,wn,fwd.eventually vn,fwd.eventually read] with z sz hw hv rt
   intro rp
   have box:lift z∈Ioo 0 a×ˢV:=⟨⟨rp,sz⟩,hv⟩
   have ht:ContinuousAt T (lift z):=(tc (lift z) box).continuousAt ((isOpen_Ioo.prod vo).mem_nhds box)
   have fit:(lift z).2.val=z.2:=congrArg Subtype.val (re z.2 hw)
   have yy:Y (lift z)=J z.1 (T (lift z)) (lift z).2:=if_pos rp
   obtain ⟨q,hq,hit⟩:=cut _ box
   refine ⟨(ht.comp (cont z hw)).div_const κ,?_,q,?_,hq⟩
   · change Y (lift z)=_;rw [yy]
     have kt:=rt rp (T (lift z))
     change J z.1 (T (lift z)) (lift z).2=H.flow.eval (time z) (G ((z.1,z.1),F.eval (-(time z)) (lift z).2.val)) at kt
     rwa [fit] at kt
   · exact hit.trans yy.symm
 · intro N near b bp
   have n' : (Subtype.val:↥W→C) ⁻¹' N∈𝓝 y:=(continuous_subtype_val.tendsto y) near
   filter_upwards [bulk _ n' b bp] with l all
   intro q eq ps;obtain ⟨r,hr,rb,m,hm,evt⟩:=all q eq ps
   refine ⟨r,⟨hr.1,rb⟩,m.val,hm.2,?_⟩
   have back:lift (r,m.val)=(r,m):=Prod.ext rfl (re m.val m.property)
   change Y (lift (r,m.val))=q.val
   rw [back];exact (if_pos hr.1).trans evt
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_old_ordinary_arm_graph_already_exhausts_the_true_chosen_separated_label_at_that_same_whole_surface_angle
#print axioms EMClassification.C30RSeatEnds.a_reached_selected_local_graph_with_its_true_material_orbit_formula_at_all_log_heights_is_exhaustive_in_the_actual_full_angle_not_only_the_open_reached_coordinate
