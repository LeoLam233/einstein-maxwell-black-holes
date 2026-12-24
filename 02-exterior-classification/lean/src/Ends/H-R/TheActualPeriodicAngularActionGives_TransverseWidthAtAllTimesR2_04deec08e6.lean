import C30RSeatEndsTrueMaterialExterior
import C30RSeatEndsTrueUniformGaussianClock
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

theorem an_actual_continuous_periodic_angular_flow_saturates_any_compact_neighborhood_into_a_compact_invariant_neighborhood_in_that_same_open_band
    {C:Type*}[TopologicalSpace C](P:StationaryFlow C)(pc:Continuous (fun w:ℝ×C=>P.eval w.1 w.2))
    (T:ℝ)(tp:0<T)(period:∀x,P.eval T x=x)(K:Set C)(kc:IsCompact K):
    ∃A:Set C,IsCompact A ∧ K⊆A ∧ ∀s x,x∈A→P.eval s x∈A:=by
  let A:=(fun w:ℝ×C=>P.eval w.1 w.2) '' ((Icc (0:ℝ) T)×ˢK)
  refine ⟨A,(isCompact_Icc.prod kc).image pc,?_,?_⟩
  · intro y hy
    exact ⟨(0,y),⟨⟨le_rfl,tp.le⟩,hy⟩,P.zero y⟩
  · rintro s x ⟨⟨t,y⟩,⟨_,yk⟩,rfl⟩
    let f:=fun u:ℝ=>P.eval u y
    have per:Function.Periodic f T:=by intro u;change P.eval (u+T) y=P.eval u y;rw [P.add,period]
    have contains:f (s+t)∈range f:=mem_range_self _
    rw [←per.image_Icc tp 0] at contains
    obtain ⟨v,hv,eq⟩:=contains
    exact ⟨(v,y),⟨by simpa using hv,yk⟩,eq.trans (P.add s t y)⟩

private theorem a_true_reached_clock_level_has_its_native_four_dimensional_written_transverse_velocity_germ
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×C→M)(γ:C→(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ)(N:(w:ℝ×C)→TVec (V w)):
    let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let D:=fun w=>mfderiv A STModel V w
    ContMDiff A STModel ∞ V→(∀w,Injective (D w))→
    (∀w,∀a b:ℝ×(ℝ×ℝ),H.g (V w) (D w a) (D w b)=γ w.2 a.2 b.2)→
    (∀u v,v≠0→0<γ u v v)→(∀w,H.g (V w) (D w (1,0)) (H.timeDirection (V w))<0)→
    (∀w,H.g (V w) (D w (1,0)) (N w)=1 ∧ (∀a:ℝ×ℝ,H.g (V w) (D w (0,a)) (N w)=0) ∧ H.g (V w) (N w) (N w)=0)→
    ∀y:C,∃p:M,V (0,y)∈(extChartAt STModel p).source ∧
      ContinuousAt (fun b:C=>V (0,b)) y ∧ ContinuousAt (fun b:C=>extChartAt STModel p (V (0,b))) y ∧
      ContinuousAt (fun b:C=>chartForward p (V (0,b)) (N (0,b))) y:=by
  intro I A D smooth rank metric pos future n
  intro y
  let e:=chartAt (ℝ×ℝ) y;let x:ℝ×(ℝ×ℝ):=(0,e y)
  let j:=fun z:ℝ×(ℝ×ℝ)=>(z.1,e.symm z.2)
  let p:=V (j x)
  have ey:y∈e.source:=mem_chart_source _ _
  have id:j x=((0:ℝ),y):=Prod.ext rfl (e.left_inv ey)
  have h:p=V (0,y):=congrArg V id
  have R:=original_material_time_and_screen_give_a_real_local_inverse_and_the_exact_Gaussian_null_row_of_the_same_stationarily_transported_physical_exponential H V γ N 0 y smooth rank metric pos future n
  have Nsm:ContinuousAt (fun z:ℝ×(ℝ×ℝ)=>chartForward p (V (j z)) (N (j z))) x:=R.1.self_of_nhds.continuousAt
  let emb:=fun a:C=>((0:ℝ),e a)
  have et:ContinuousAt emb y:=continuousAt_const.prodMk (e.continuousAt ey)
  have actual:ContinuousAt (fun b:C=>V (0,b)) y:=smooth.continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have cp:V (0,y)∈(extChartAt STModel p).source:=h ▸ mem_extChartAt_source (I:=STModel) p
  have ambient:ContMDiffAt STModel STModel ∞ (extChartAt STModel p) (V (0,y)):=contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using cp)
  refine ⟨p,cp,actual,ContinuousAt.comp (g:=(extChartAt STModel p)) (f:=fun b:C=>V (0,b)) (x:=y) ambient.continuousAt actual,?_⟩
  have comp:ContinuousAt ((fun z:ℝ×(ℝ×ℝ)=>chartForward p (V (j z)) (N (j z))) ∘ emb) y:=
    ContinuousAt.comp (g:=fun z:ℝ×(ℝ×ℝ)=>chartForward p (V (j z)) (N (j z))) (f:=emb) (x:=y) Nsm et
  apply comp.congr
  filter_upwards [e.open_source.mem_nhds ey] with a ha
  have own:j (emb a)=((0:ℝ),a):=Prod.ext rfl (e.left_inv ha)
  exact congrArg (fun w:ℝ×C=>chartForward p (V w) (N w)) own

/-- The physical collar need not be compact as a whole. The true period
traps an angular neighborhood of each real label in a compact invariant
carrier; on that one carrier the compact-flight theorem applies to the
original normal's actual geodesics. Ambient smoothness and the original
positive-side test are still taken in the surrounding OPEN label manifold,
not on a fictitious smooth manifold without boundary on the closed disk. -/
theorem each_actual_periodic_ordinary_label_has_a_compact_invariant_angular_neighborhood_and_one_uniform_signed_radius_for_the_original_flights_and_the_true_DOC_reference_at_every_real_time
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(P:StationaryFlow C)(V:ℝ×C→M)
    (γ:C→(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ)(N:(w:ℝ×C)→TVec (V w))(T:ℝ)(tp:0<T)
    (pc:Continuous (fun z:ℝ×C=>P.eval z.1 z.2))(period:∀x,P.eval T x=x):
    let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let D:=fun w=>mfderiv A STModel V w
    let Λ:=fun (r:ℝ)(w:ℝ×C)=>(V w,r • N w)
    let J:=fun r w=>H.actualExpBase (Λ r w)
    ContMDiff A STModel ∞ V→(∀w,Injective (D w))→
    (∀w,∀a b:ℝ×(ℝ×ℝ),H.g (V w) (D w a) (D w b)=γ w.2 a.2 b.2)→
    (∀x v,v≠0→0<γ x v v)→(∀w,H.g (V w) (D w (1,0)) (H.timeDirection (V w))<0)→
    (∀w,H.g (V w) (D w (1,0)) (N w)=1 ∧ (∀a:ℝ×ℝ,H.g (V w) (D w (0,a)) (N w)=0) ∧ H.g (V w) (N w) (N w)=0)→
    (∀w,0<H.g (V w) (N w) (H.timeDirection (V w)))→(∀w,V w∈H.Hplus)→
    (∀s w,H.stationaryPhase s (V w,N w)=(V (w.1+s,P.eval s w.2),N (w.1+s,P.eval s w.2)))→
    (∀t y,∀ᶠ z:ℝ×(ℝ×C) in 𝓝 (0,(t,y)),J z.1 z.2∈H.outside ↔ 0<z.1) ∧
    ∀K:Set C,IsCompact K→∃D₀:Set C,IsCompact D₀ ∧ K⊆D₀ ∧
      (∀s y,y∈D₀→P.eval s y∈D₀) ∧ ∃ε>0,
        (∀r∈Ioo (-ε) ε,∀v:ℝ×C,v.2∈D₀→H.Flight 1 (Λ r v) (H.actualExpPhase (Λ r v)) ∧
           ∀s,J r (v.1+s,P.eval s v.2)=H.flow.eval s (J r v)) ∧
        (∀r∈Ioo (0:ℝ) ε,∀v:ℝ×C,v.2∈D₀→J r v∈H.outside):=by
  classical
  intro I A D Λ J sm rank metric pos future normal past honest eq
  have side(t:ℝ)(y:C):∀ᶠ z:ℝ×(ℝ×C) in 𝓝 (0,(t,y)),J z.1 z.2∈H.outside ↔ 0<z.1:=by
    let E:=ℝ×(ℝ×ℝ);let L:=𝓘(ℝ,E);let e:=chartAt (ℝ×ℝ) y
    let Z:=fun a:E=>(a.1,e.symm a.2);let b:=V∘Z
    let x:E:=(t,e y);let p:=b x;let c:=extChartAt STModel p
    let F:=fun a:ℝ×E=>c (J a.1 (Z a.2))
    have ey:y∈e.source:=mem_chart_source _ _
    have ex:x.2∈e.target:=e.map_source ey
    have own:=writing_the_same_material_immersion_in_any_of_its_true_angle_charts_pays_its_rank_screen_and_the_same_transverse_null_on_the_whole_open_room H V y γ N sm rank metric pos future normal x ex
    obtain ⟨ns,⟨G,gx,gp,forward,back,gs,lr,rl⟩,d,dp,U,uo,ux,reg⟩:=original_material_time_and_screen_give_a_real_local_inverse_and_the_exact_Gaussian_null_row_of_the_same_stationarily_transported_physical_exponential H V γ N t y sm rank metric pos future normal
    have nb:∀ᶠ a:ℝ×E in 𝓝 (0,x),J a.1 (Z a.2)∈c.source:=by
      filter_upwards [(isOpen_Ioo.prod uo).mem_nhds (show ((0:ℝ),x)∈Ioo (-d) d×ˢU from ⟨⟨neg_lt_zero.mpr dp,dp⟩,ux⟩)] with a ha
      exact (reg a ha).1
    have transverse:=the_native_four_dimensional_Gaussian_room_of_an_actual_material_horizon_sheet_has_its_exact_open_positive_physical_DOC_half_and_real_derivative_isomorphism_at_the_axis
      H b (fun a:E=>N (Z a)) x ((1,0):E) own.1 (Eventually.of_forall (fun a:E=>honest (Z a)))
      (own.2.2.1 _) own.2.2.2.1 (own.2.2.2.2.2.2 _) (normal (Z x)).2.2 (past (Z x))
      ns.self_of_nhds nb ⟨G.symm,back,gs.differentiableAt (by simp),rl⟩
    let write:=fun z:ℝ×(ℝ×C)=>(z.1,(z.2.1,e z.2.2))
    have map:ContinuousAt write ((0:ℝ),(t,y)):=continuousAt_fst.prodMk
        ((continuousAt_fst.comp continuousAt_snd).prodMk ((e.continuousAt ey).comp (continuousAt_snd.comp continuousAt_snd)))
    have enter:∀ᶠ a:ℝ×(ℝ×C) in 𝓝 (0,(t,y)),a.2.2∈e.source:=
      (continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ey)
    filter_upwards [map.tendsto.eventually transverse.2.2.2,enter] with z here h
    have zr:Z (write z).2=z.2:=Prod.ext rfl (e.left_inv h)
    exact zr ▸ here


  refine ⟨side,?_⟩
  intro K kc
  obtain ⟨D₀,dc,sub,inv⟩:=an_actual_continuous_periodic_angular_flow_saturates_any_compact_neighborhood_into_a_compact_invariant_neighborhood_in_that_same_open_band P pc T tp period K kc
  letI :CompactSpace ↥D₀:=isCompact_iff_compactSpace.mp dc
  let P₀:StationaryFlow ↥D₀:=
    ⟨(fun s x=>⟨P.eval s x.val,inv _ _ x.property⟩),(fun x=>Subtype.ext (P.zero _)),fun s t x=>Subtype.ext (P.add _ _ _)⟩
  let emb:=fun v:ℝ×D₀=>(v.1,v.2.val)
  let V₀:=V∘emb;let N₀:=fun x:ℝ×D₀=>N (emb x)
  let J₀:=fun (r:ℝ)(v:ℝ×D₀)=>J r (emb v)
  have move(s:ℝ)(w:ℝ×D₀):H.stationaryPhase s (V₀ w,N₀ w)=(V₀ (w.1+s,P₀.eval s w.2),N₀ (w.1+s,P₀.eval s w.2)):=eq s (emb w)
  have base:=a_true_reached_clock_level_has_its_native_four_dimensional_written_transverse_velocity_germ H V γ N sm rank metric pos future normal
  have native(y:D₀):∃p:M,V₀ (0,y)∈(extChartAt STModel p).source ∧
       ContinuousAt (fun b:D₀=>V₀ (0,b)) y ∧ ContinuousAt (fun b:D₀=>extChartAt STModel p (V₀ (0,b))) y ∧
       ContinuousAt (fun b:D₀=>chartForward p (V₀ (0,b)) (N₀ (0,b))) y:=by
    obtain ⟨p,srcP,a,b,c⟩:=base y.val
    exact ⟨p,srcP,a.comp continuous_subtype_val.continuousAt,b.comp continuous_subtype_val.continuousAt,c.comp continuous_subtype_val.continuousAt⟩
  obtain ⟨δ,dp,actual⟩:=the_compact_true_clock_level_and_its_own_equivariant_outward_normals_have_one_common_two_sided_original_spacetime_exponential_on_the_whole_unbounded_material_sheet H P₀ V₀ N₀ move native
  have entered(y:D₀):∀ᶠ z:ℝ×D₀ in 𝓝 (0,y),0<z.1→J₀ z.1 (0,z.2)∈H.outside:=by
    let e:=fun z:ℝ×D₀=>(z.1,((0:ℝ),z.2.val))
    have ec:Continuous e:=continuous_fst.prodMk (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
    exact (ec.continuousAt.tendsto.eventually (side 0 y.val)).mono (fun v h=>h.mpr)
  obtain ⟨ε,ep,small,j,value,_,_⟩:=the_whole_original_transported_positive_collar_is_in_the_actual_DOC_and_every_height_including_the_actual_recut_factors_through_its_own_genuine_zero_time_reference H P₀ id J₀ δ dp entered (fun r hr t w=>(actual r ⟨(neg_lt_zero.mpr dp).trans hr.1,hr.2⟩ w).2.2.1 t)
  refine ⟨D₀,dc,sub,inv,ε,ep,?_,?_⟩
  · intro r hr v hv
    have h:=actual r ⟨(neg_le_neg small).trans_lt hr.1,hr.2.trans_le small⟩ (v.1,⟨v.2,hv⟩)
    exact ⟨h.1,h.2.2.1⟩
  · intro r hr v hv
    let w:ℝ×D₀:=(v.1,⟨v.2,hv⟩)
    change J₀ r w∈H.outside
    rw [←value (⟨r,hr⟩:Ioo (0:ℝ) ε) w]
    exact (j ⟨r,hr⟩ w).property
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_actual_periodic_ordinary_label_has_a_compact_invariant_angular_neighborhood_and_one_uniform_signed_radius_for_the_original_flights_and_the_true_DOC_reference_at_every_real_time
