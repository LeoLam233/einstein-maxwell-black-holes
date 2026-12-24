import C30RSeatEndsTheActualObserverNormalizedNormalExponentialOfOneCompactMaterialCornerBodyHasAUniformSignedSquareOfPhysicalFourDimensionalLocalInversesR3
import C30RSeatEndsTheBalancedMaterialFrameHasAnActualSmoothInverseFromBothPositivePhysicalNullAxesRecoveringItsTrueRadiusAndStationaryTimeR3
import TOD6_OTHER_END_ACTUAL_C30R_THE_PHYSICAL_BALANCED_SECTION_HAS_A_LOCALLY_HOMEOMORPHIC_PROJECTION_TO_THE_ACTUAL_ORBIT_MANIFOLD_AND_THE_MULTIPLICITY_OF_EACH_FULL_STATIONARY_COLLAR_EVENT_IS_EXACTLY_ITS_OWN_PROJECTED_FIBRE_R2
open Set Function Filter Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

private theorem material_inverse_on_its_true_germ {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
    (f:X→Y):IsLocalHomeomorphOn f {x|MaterialRoomAt f x}:=by
  apply IsLocalHomeomorphOn.mk
  rintro x ⟨e,ex,germ⟩
  let W:=interior {z|f z=e z}
  have w:x∈W:=mem_interior_iff_mem_nhds.mpr germ
  refine ⟨e.restrOpen W isOpen_interior,⟨ex,w⟩,?_⟩
  intro z hz
  exact (show z∈{q|f q=e q} from interior_subset hz.2)

def NativeBalancedReferenceOn (H:ClassificationInput (M:=M) (S:=S)){C:Type*}[TopologicalSpace C]
    (F:ℝ×ℝ×C→M)(w:C→ℝ)(δ:ℝ):Prop:=
  let X:=↥(Ioo (0:ℝ) δ)×C
  let W:=fun x:X=>F (x.1.val*Real.exp (w x.2),x.1.val*Real.exp (-w x.2),x.2)
  ∃i:X→H.actualOutsideOpen,(∀x,(i x).val=W x) ∧
    let b:=fun x:X=>H.actualOrbitProjection (i x)
    let J:=fun z:ℝ×X=>H.flow.eval z.1 (i z.2).val
    IsLocalHomeomorph b ∧ IsLocalHomeomorph J ∧ IsOpen (range J) ∧ range J⊆H.outside ∧
      ∀q:H.actualOutsideOpen,Nonempty (↥{z:ℝ×X|J z=q.val}≃ₜ↥{x:X|b x=H.actualOrbitProjection q})

/-- Work in group-time coordinates from the actual balanced cut, not in the
(nonstationary) logarithmic gauge. A small enough radius works on the entire
compact angular body. Thus the zero-time b and its full spacetime saturation
both have honest local open inverses and have exactly the same fibres.
This does not use the actual cut's moving-angle map or assert its invertibility. -/
theorem the_actual_physical_moving_balance_on_its_true_open_compact_angular_body_owns_the_original_local_quotient_reference_and_its_entire_spacetime_fibre
    {Y:Type*}[TopologicalSpace Y](H:ClassificationInput (M:=M) (S:=S))(O:TopologicalSpace.Opens Y)
    (kc:IsCompact (O:Set Y))(F:ℝ×ℝ×Y→M)(w:↥O→ℝ)(wc:Continuous w)
    (U:OpenPartialHomeomorph (ℝ×ℝ×↥O) (ℝ×ℝ×↥O))(us:U.source={z|0<z.2.1})
    (uz:∀r y,U (0,r,y)=(r*Real.exp (w y),r*Real.exp (-w y),y))
    (d R:ℝ)(dp:0<d)(Rp:0<R)
    (regular:∀y∈O,∀a b:ℝ,|a|<d→|b|<d→MaterialRoomAt F (a,b,y))
    (anchor:∀r∈Ioo (0:ℝ) R,∀y:↥O,F (r*Real.exp (w y),r*Real.exp (-w y),y.val)∈H.outside)
    (motion:∀r∈Ioo (0:ℝ) R,∀t:ℝ,∀y:↥O,let z:=U (t,r,y)
      F (z.1,z.2.1,z.2.2.val)=H.flow.eval t (F (r*Real.exp (w y),r*Real.exp (-w y),y.val))):
    ∃a>0,a≤R ∧ NativeBalancedReferenceOn H (fun z:ℝ×ℝ×↥O=>F (z.1,z.2.1,z.2.2.val)) w a:=by
  classical
  let C:=↥O
  letI :CompactSpace C:=isCompact_iff_compactSpace.mp kc
  let maxW:=fun x:C=>max (Real.exp (w x)) (Real.exp (-w x))
  have mx:Continuous maxW:=(Real.continuous_exp.comp wc).max (Real.continuous_exp.comp wc.neg)
  obtain ⟨L,ub⟩:=(isCompact_range mx).bddAbove
  let K:=|L|+1
  have kp:0<K:=by dsimp only [K];positivity
  have bnd(x:C):Real.exp (w x)≤K ∧ Real.exp (-w x)≤K:=by
    have a:maxW x≤L:=ub ⟨x,rfl⟩
    have b:L≤K:=by dsimp only [K];linarith [le_abs_self L]
    exact ⟨(le_max_left _ _).trans (a.trans b),(le_max_right _ _).trans (a.trans b)⟩
  let a:=min R (d/K)
  have ap:0<a:=lt_min Rp (div_pos dp kp)
  have ar:a≤R:=min_le_left _ _
  let X:=↥(Ioo (0:ℝ) a)×C
  let i:X→H.actualOutsideOpen:=fun x=>⟨F (x.1.val*Real.exp (w x.2),x.1.val*Real.exp (-w x.2),x.2.val),
    anchor x.1.val ⟨x.1.property.1,x.1.property.2.trans_le ar⟩ x.2⟩
  let J:=fun x:ℝ×X=>H.flow.eval x.1 (i x.2).val
  let ir:=fun z:ℝ×X=>(z.1,z.2.1.val,z.2.2)
  let ip:=fun z:ℝ×ℝ×C=>(z.1,z.2.1,z.2.2.val)
  let good:Set (ℝ×ℝ×Y):={z|MaterialRoomAt F z}
  let S₀:Set (ℝ×X):={z|z.1=0}
  have ri:Topology.IsOpenEmbedding ir:=
    Topology.IsOpenEmbedding.id.prodMap (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id)
  have pi:Topology.IsOpenEmbedding ip:=
    Topology.IsOpenEmbedding.id.prodMap (Topology.IsOpenEmbedding.id.prodMap O.isOpen.isOpenEmbedding_subtypeVal)
  have ul:IsLocalHomeomorphOn U U.source:=by
    apply IsLocalHomeomorphOn.mk
    exact fun x hx=>⟨U,hx,fun _ _=>rfl⟩
  have ur:IsLocalHomeomorphOn (U∘ir) S₀:=ul.comp ri.isLocalHomeomorph.isLocalHomeomorphOn (fun z _=>us.symm ▸ z.2.1.property.1)
  have pr:IsLocalHomeomorphOn (ip∘(U∘ir)) S₀:=(pi.isLocalHomeomorph.isLocalHomeomorphOn (s:=univ)).comp ur (mapsTo_univ _ _)
  have central:MapsTo (ip∘(U∘ir)) S₀ good:=by
    rintro ⟨t,r,y⟩ ht
    change t=0 at ht
    subst t
    change MaterialRoomAt F (ip (U (0,r.val,y)))
    rw [uz r.val y]
    have v:r.val*K<d:=(lt_div_iff₀ kp).mp (r.property.2.trans_le (min_le_right _ _))
    have side(c:ℝ)(cp:0<c)(cq:c≤K):|r.val*c|<d:=by
      rw [abs_of_pos (mul_pos r.property.1 cp)]
      exact (mul_le_mul_of_nonneg_left cq r.property.1.le).trans_lt v
    exact regular y.val y.property _ _ (side _ (Real.exp_pos _) (bnd y).1) (side _ (Real.exp_pos _) (bnd y).2)
  have read:F∘(ip∘(U∘ir))=J:=by
    funext z
    exact motion z.2.1.val ⟨z.2.1.property.1,z.2.1.property.2.trans_le ar⟩ z.1 z.2.2
  have atZero:IsLocalHomeomorphOn J S₀:=read ▸ (material_inverse_on_its_true_germ F).comp pr central
  let P:StationaryFlow C:={eval:=fun _ x=>x,zero:=fun _=>rfl,add:=fun _ _ _=>rfl}
  have pc:Continuous (fun z:ℝ×C=>P.eval z.1 z.2):=continuous_snd
  obtain ⟨loc,op,_,inc,_,_,_,_⟩:=H.other_end_actual_the_balanced_physical_section_has_one_full_stationary_collar_and_its_true_quotient_graph_formula P (fun _=>continuous_id) i atZero
  obtain ⟨bl,_,_,fib⟩:=H.other_end_actual_the_same_balanced_section_and_its_full_stationary_tube_have_the_same_actual_orbit_multiplicities_and_the_spatial_projection_is_locally_invertible P pc i atZero
  refine ⟨a,ap,ar,i,fun _=>rfl,bl,loc,op,inc,?_⟩
  intro q
  obtain ⟨B,_,_⟩:=fib q
  let E:=fun z:ℝ×X=>restrictedOrbitFlow H.flow H.outside (fun s _ hp=>H.outside_stationary s hp) z.1 (i z.2)
  have sets:{z:ℝ×X|J z=q.val}={z:ℝ×X|E z=q}:=by
    ext z;exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
  exact ⟨(Homeomorph.setCongr sets).trans B⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_physical_moving_balance_on_its_true_open_compact_angular_body_owns_the_original_local_quotient_reference_and_its_entire_spacetime_fibre
