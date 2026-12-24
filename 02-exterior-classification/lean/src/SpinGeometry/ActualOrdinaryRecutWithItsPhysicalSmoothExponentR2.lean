import C30RSeatEndsActualSinglePositiveCollar
import C30RSeatEndsSamePositiveSectionHeight
import C30RSeatEndsMaterialRecutTimeColumn
import C30RSeatEndsSourceRimExhaustion
import C30RSeatEndsNativeAngleInverse
import C30RSeatEndsOneCompactOrdinaryPhysicalReferenceHasUniformSmoothRooms
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem pure_future_open (H:ClassificationInput (M:=M) (S:=S)):
    IsOpen (chronoFuture H.g H.timeDirection H.saturatedEnd):=by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨q,hq,clock⟩
  exact Filter.mem_of_superset ((chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction q).mem_nhds clock) (fun x hx=>⟨q,hq,hx⟩)

/-- For a pure finite component of the actual R20 section, construct one
native unbounded material clock, its original transverse exponential, and a
single true height of that same section on a full positive collar, uniformly
isolated from the other crossings in the same original physical clock.
Its quotient is the reference projection AFTER the moving angular recut.
Every actual nearby point of the section lies on that graph even after an arbitrary shrink of radius and of the angular neighbourhood. -/
theorem the_same_true_ordinary_recut_retains_its_original_positive_screen_and_signed_smooth_exponential
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)):
    let C:=c.val;let Q:=if up then H else H.horizonTimeReverse;let q:=fun y:C=>y.val.val.point
    ∃(chart:ChartedSpace (ℝ×ℝ) C)(P:StationaryFlow C)(u:C→ℝ)(V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w)),
      letI :ChartedSpace (ℝ×ℝ) C:=chart
      let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let D:=fun w=>mfderiv A STModel V w
      IsManifold I ∞ C ∧ ContMDiff I RModel ∞ u ∧ (∃B:ℝ,∀y,|u y|≤B) ∧ (∀y,V (u y,y)=q y) ∧
      ContMDiff A I ∞ (fun z:ℝ×C=>P.eval z.1 z.2) ∧ ContMDiff A STModel ∞ V ∧ (∀w,Injective (D w)) ∧
      (∀w a b,Q.g (V w) (D w a) (D w b)=H.actualOrdinarySectionForm q w.2 a.2 b.2) ∧
      (∀y v,v≠0→0<H.actualOrdinarySectionForm q y v v) ∧
      (∀y,Q.actualExpBase (V (u y,y),(0:ℝ) • N (u y,y))=q y) ∧
      (∀t y,∃G:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,((0:ℝ),(t,y))∈G.source ∧
        (fun z:ℝ×(ℝ×C)=>Q.actualExpBase (V z.2,z.1 • N z.2))=ᶠ[𝓝 ((0:ℝ),(t,y))]G) ∧
      (∃d>0,∀r∈Ioo (-d) d,∀y:C,ContMDiffAt (RModel.prod A) STModel ∞
          (fun z:ℝ×(ℝ×C)=>Q.actualExpBase (V z.2,z.1 • N z.2)) (r,(0,y))) ∧
      ∃ε>0,∃δ>0,δ≤ε ∧ ∃η>0,∃j:↥(Ioo (0:ℝ) ε)→ℝ×C→H.actualOutsideOpen,∃h:ℝ×C→ℝ,
       (∀r w,(j r w).val=Q.actualExpBase (V w,r.val • N w)) ∧
       (∀r s w,(j r (w.1+s,P.eval s w.2)).val=H.flow.eval (orientedStationaryTime up s) (j r w).val) ∧
       (∀y,h (0,y)=u y) ∧
       (∀y:C,let e:=chartAt (ℝ×ℝ) y;∃b:ℝ×(ℝ×ℝ)→ℝ,b (0,e y)=u y ∧ ContDiffAt ℝ ∞ b (0,e y) ∧
          ∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→h z=b (z.1,e z.2)) ∧
       (∀t y,∀ᶠ w:ℝ×(ℝ×C) in 𝓝 ((0:ℝ),(t,y)),Q.actualExpBase (V w.2,w.1 • N w.2)∈H.outside↔0<w.1) ∧
       (∀y:C,∀O∈𝓝 y,∀a>0,∀ᶠ p:M in 𝓝 (q y),∀m:p∈H.outside,(⟨p,m⟩:H.outside)∈R.sectionSet→
          ∃r:↥(Ioo (0:ℝ) ε),r.val<a ∧ r.val<δ ∧ ∃z∈O,(j r (h (r.val,z),z)).val=p) ∧
       ∀r:↥(Ioo (0:ℝ) ε),r.val<δ→∀y:C,let v:=h (r.val,y)
         |v-u y|<η ∧ j r (v,y)∈R.sectionSet ∧
         (∀t,|t-u y|<η→(j r (t,y)∈R.sectionSet ↔ t=v)) ∧
         H.actualOrbitProjection (j r (v,y))=H.actualOrbitProjection (j r (0,P.eval (-v) y)):=by
  classical
  intro C Q q
  obtain ⟨ch,P,u,V,N,man,us,ub,edge,ps,vs,rank,metric,pos,fut,normal,motion,axis,side,⟨ε,ep,j,read,sh,fac⟩,flights⟩:=
    every_pure_finite_component_of_the_actual_original_degree_one_section_produces_its_own_uniform_positive_physical_DOC_collar_and_the_true_reference_quotient_for_every_material_height R c up ord
  letI :ChartedSpace (ℝ×ℝ) ↥C:=ch
  letI :IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C:=man
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨l,lc⟩:=c.property
  have compact:IsCompact C:=by change IsCompact c.val;rw [←lc];exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
  letI :CompactSpace ↥C:=isCompact_iff_compactSpace.mp compact
  let I:=𝓘(ℝ,ℝ×ℝ);let E:=ℝ×(ℝ×ℝ);let A:=RModel.prod I
  let J:=fun (r:ℝ)(w:ℝ×C)=>Q.actualExpBase (V w,r • N w)
  let γ:=H.actualOrdinarySectionForm q
  obtain ⟨δs,δpos,δroom⟩:=
    the_actual_compact_ordinary_angular_screen_and_its_inward_normal_give_one_uniform_signed_width_with_genuine_smooth_material_chart_inverses_near_every_zero_time_reference_point Q V γ N vs rank metric pos fut normal
  have retainedSmooth : ∃d>0,∀r∈Ioo (-d) d,∀y:C,
      ContMDiffAt (RModel.prod A) STModel ∞ (fun z:ℝ×(ℝ×C)=>J z.1 z.2) (r,(0,y)) := by
    refine ⟨δs,δpos,?_⟩
    intro r hr y
    obtain ⟨G,inside,_,properties⟩:=δroom r hr y
    exact (properties _ inside).1
  have gQ:Q.g=H.g:=by cases up <;> rfl
  have orig(y:C):let p:=q y;(p∈H.HplusClosed ∧ p∉H.HminusClosed) ∨ (p∈H.HminusClosed ∧ p∉H.HplusClosed):=by
    have hp:=ord y.val y.property
    cases up
    · have op:IsOpen (chronoPast H.g H.timeDirection H.saturatedEnd):=H.horizonTimeReverse_chronoFuture ▸ pure_future_open H.horizonTimeReverse
      exact Or.inr ⟨hp.1,fun k=>k.2 (op.interior_eq.symm ▸ hp.2)⟩
    · have op:=pure_future_open H
      exact Or.inl ⟨hp.1,fun k=>k.2 (op.interior_eq.symm ▸ hp.2)⟩
  have sides(y:C):∀ᶠ w:(ℝ×C)×ℝ in 𝓝 ((0,y),u y),0<w.1.1→J w.1.1 (w.2,w.1.2)∈H.outside:=by
    let trans:=fun w:(ℝ×C)×ℝ=>(w.1.1,(w.2,w.1.2))
    have cv:Continuous trans:=by dsimp only [trans];fun_prop
    have near:Tendsto trans (𝓝 (((0:ℝ),y),u y)) (𝓝 ((0:ℝ),(u y,y))):=cv.continuousAt
    exact (near.eventually (side (u y) y)).mono (fun w h=>h.mpr)
  have localRooms(y:C):let e:=chartAt (ℝ×ℝ) y
      let K:=fun w:E×ℝ=>J w.1.1 (w.2,e.symm w.1.2)
      let a:E×ℝ:=((0,e y),u y);let k:=mfderiv 𝓘(ℝ,E×ℝ) STModel K a ((0:E),1)
      K a=q y ∧ ContMDiffAt 𝓘(ℝ,E×ℝ) STModel ∞ K a ∧ k≠0 ∧ H.g (K a) k k=0:=by
    intro e K a k
    let Z:=fun z:E=>(z.1,e.symm z.2);let b:=V∘Z;let x:E:=(u y,e y);let p:=b x
    let D:=fun z:E=>mfderiv 𝓘(ℝ,E) STModel b z;let i:E:=(1,0)
    have ey:y∈e.source:=mem_chart_source _ _
    have xU:x.2∈e.target:=e.map_source ey
    have written:=writing_the_same_material_immersion_in_any_of_its_true_angle_charts_pays_its_rank_screen_and_the_same_transverse_null_on_the_whole_open_room Q V y γ N vs rank metric pos fut normal x xU
    obtain ⟨ns,_,d,dp,U,uo,ux,rr⟩:=original_material_time_and_screen_give_a_real_local_inverse_and_the_exact_Gaussian_null_row_of_the_same_stationarily_transported_physical_exponential Q V γ N (u y) y vs rank metric pos fut normal
    have src:∀ᶠ z:ℝ×E in 𝓝 (0,x),J z.1 (Z z.2)∈(extChartAt STModel p).source:=by
      filter_upwards [(isOpen_Ioo.prod uo).mem_nhds (show ((0:ℝ),x)∈Ioo (-d) d×ˢU from ⟨⟨neg_lt_zero.mpr dp,dp⟩,ux⟩)] with z hz
      exact (rr z hz).1
    obtain ⟨v0,ks,dk⟩:=writing_the_true_normal_exponential_with_the_physical_angular_and_radial_coordinates_first_keeps_the_original_sheet_time_derivative_exactly_on_the_zero_section Q b (fun z:E=>N (Z z)) (u y) (e y) written.1 ns.self_of_nhds src
    have zy:Z x=(u y,y):=Prod.ext rfl (e.left_inv ey)
    have axisEq:K a=q y:=v0.trans ((congrArg V zy).trans (edge y))
    have nz:D x i≠0:=fun bad=> (show i≠0 from fun v=>one_ne_zero (congrArg Prod.fst v)) (written.2.1 (bad.trans (map_zero _).symm))
    have original:H.g (K a) k k=0:=by
      change H.g (K a) k k=0
      rw [←gQ,show k=D x i from dk,show K a=p from v0]
      exact written.2.2.1 i
    exact ⟨axisEq,ks,fun eq=>nz (dk.symm.trans eq),original⟩
  have nativeTube(t:ℝ)(y:C):∃G:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,((0:ℝ),(t,y))∈G.source ∧ (fun w:ℝ×(ℝ×C)=>J w.1 w.2)=ᶠ[𝓝 ((0:ℝ),(t,y))]G:=by
    let e:=chartAt (ℝ×ℝ) y;let x:E:=(t,e y);let Z:=fun z:E=>(z.1,e.symm z.2);let p:=V (Z x)
    obtain ⟨⟨G,gx,_,eq,_,_,_,_⟩,d,dp,U,uo,ux,phys⟩:=axis t y
    apply the_genuine_written_inverse_at_each_ordinary_material_angle_is_a_true_local_open_inverse_on_the_whole_native_product_not_a_change_of_angular_label (fun w:ℝ×(ℝ×C)=>J w.1 w.2) t y p
    · filter_upwards [(isOpen_Ioo.prod uo).mem_nhds (show ((0:ℝ),x)∈Ioo (-d) d×ˢU from ⟨⟨neg_lt_zero.mpr dp,dp⟩,ux⟩)] with z hz
      exact (phys z hz).1
    · exact ⟨G,gx,eq⟩
  have zero(y:C):J 0 (u y,y)=q y:=by
    let e:=chartAt (ℝ×ℝ) y
    have eq:(e.symm (e y))=y:=e.left_inv (mem_chart_source _ _)
    have h:= (localRooms y).1
    change J 0 (u y,e.symm (e y))=q y at h
    rwa [eq] at h
  obtain ⟨d,dp,η,hp,h,h0,cross,native⟩:=the_same_original_section_in_its_genuine_ordinary_clock_rooms_has_one_actual_positive_height_and_one_uniform_uniqueness_strip_over_the_whole_marked_native_component R (fun y:C=>y.val) J u us.continuous orig zero sides (fun y=>(localRooms y).2)
  have final:∀r:↥(Ioo (0:ℝ) ε),r.val<min d ε→∀y:C,let v:=h (r.val,y)
      |v-u y|<η ∧ j r (v,y)∈R.sectionSet ∧ (∀t,|t-u y|<η→(j r (t,y)∈R.sectionSet↔t=v)) ∧
      H.actualOrbitProjection (j r (v,y))=H.actualOrbitProjection (j r (0,P.eval (-v) y)):=by
    intro r sm y v
    have val:=cross (r.val,y) r.property.1 (sm.trans_le (min_le_left _ _))
    have same(t:ℝ):(∃o:J r.val (t,y)∈H.outside,(⟨J r.val (t,y),o⟩:H.outside)∈R.sectionSet) ↔ j r (t,y)∈R.sectionSet:=by
      constructor
      · rintro ⟨o,m⟩
        exact (show (⟨J r.val (t,y),o⟩:H.outside)=j r (t,y) from Subtype.ext (read r (t,y)).symm) ▸ m
      · intro m
        have val:(j r (t,y)).val=J r.val (t,y):=read r (t,y)
        have rmem:J r.val (t,y)∈H.outside:=by rw [←val];exact (j r (t,y)).property
        exact ⟨rmem,(show j r (t,y)=(⟨J r.val (t,y),rmem⟩:H.outside) from Subtype.ext (read r (t,y))) ▸ m⟩
    exact ⟨val.1,(same v).mp val.2.1,fun t small=>(same t).symm.trans (val.2.2 t small),fac (fun z=>h (z.1.val,z.2)) (r,y)⟩
  refine ⟨ch,P,u,V,N,man,us,ub,edge,ps,vs,rank,metric,pos,zero,nativeTube,retainedSmooth,ε,ep,min d ε,lt_min dp ep,min_le_right _ _,η,hp,j,h,read,sh,h0,native,side,?_,final⟩
  intro y
  exact a_genuine_signed_spacetime_inverse_at_an_original_mark_and_uniqueness_in_the_true_material_clock_exhaust_every_nearby_point_of_the_physical_section_by_its_positive_recut H.outside R.sectionSet (fun w:ℝ×(ℝ×C)=>J w.1 w.2) u us.continuous h ε (min d ε) η ep (lt_min dp ep) hp j read (fun r hr y=>(final r hr y).2.2.1) y (q y) (zero y) (nativeTube (u y) y) (side (u y) y)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_true_ordinary_recut_retains_its_original_positive_screen_and_signed_smooth_exponential
