import C30RSeatEndsOriginalSourceRosterAtTheTrueCore
import C30RSeatEndsOneCompactOrdinaryPhysicalReferenceHasUniformSmoothRooms
import C30RSeatEndsTheSamePhysicalSectionHasDisjointOriginalLabelledCountingRoomsOutsideOneHonestCompactQuotientRemainderBeforeCountingAnyReferenceFibreR2
import C30RSeatEndsActualSinglePositiveCollar
import C30RSeatEndsSamePositiveSectionHeight
import C30RSeatEndsMaterialRecutTimeColumn
import C30RSeatEndsSourceRimExhaustion
import C30RSeatEndsNativeAngleInverse
import C30RSeatEndsOneActualOrdinaryR20EndOwnsItsFullSourceRecutTheOriginalFiniteConormalAndTheMovingIsometriesOfTheSamePhysicalAngularAreaR3
import C30RSeatEndsEmbeddedOneSidedRecut
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]


def OriginalPhysicalOrdinaryTubeForItsRegisteredReference
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(up:Bool)(chart:ChartedSpace (ℝ×ℝ) ↥c.val)
    (P:StationaryFlow ↥c.val)(T₀:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w)):Prop:=
    let C:=c.val;let Q:=if up then H else H.horizonTimeReverse;let q:=fun y:C=>y.val.val.point
      letI :ChartedSpace (ℝ×ℝ) C:=chart
      let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let D:=fun w=>mfderiv A STModel V w
      let Λ:=fun (r:ℝ)(w:ℝ×C)=>(V w,r • N w)
      let J:=fun (r:ℝ)(w:ℝ×C)=>Q.actualExpBase (Λ r w)
      IsManifold I ∞ C ∧ ContMDiff I RModel ∞ T₀ ∧ (∃B:ℝ,∀y,|T₀ y|≤B) ∧
      (∀y,V (T₀ y,y)=q y) ∧ ContMDiff A I ∞ (fun z:ℝ×C=>P.eval z.1 z.2) ∧
      ContMDiff A STModel ∞ V ∧ (∀w,Injective (D w)) ∧
      (∀w a b,Q.g (V w) (D w a) (D w b)=H.actualOrdinarySectionForm q w.2 a.2 b.2) ∧
      (∀y a,a≠0→0<H.actualOrdinarySectionForm q y a a) ∧
      (∀w,Q.g (V w) (D w (1,0)) (Q.timeDirection (V w))<0) ∧
      (∀w,Q.g (V w) (D w (1,0)) (N w)=1 ∧ (∀a:ℝ×ℝ,Q.g (V w) (D w (0,a)) (N w)=0) ∧ Q.g (V w) (N w) (N w)=0) ∧
      (∀s w,H.stationaryPhase (orientedStationaryTime up s) (V w,N w)=(V (w.1+s,P.eval s w.2),N (w.1+s,P.eval s w.2))) ∧
      (∀t y,∀ᶠ z:ℝ×(ℝ×C) in 𝓝 (0,(t,y)),J z.1 z.2∈H.outside ↔ 0<z.1) ∧
      (∃ε>0,∃j:↥(Ioo (0:ℝ) ε)→ℝ×C→H.actualOutsideOpen,
        (∀r w,(j r w).val=J r.val w) ∧
        (∀r t w,(j r (w.1+t,P.eval t w.2)).val=H.flow.eval (orientedStationaryTime up t) (j r w).val) ∧
        let b:=fun z:↥(Ioo (0:ℝ) ε)×C=>H.actualOrbitProjection (j z.1 (0,z.2))
        ∀h:↥(Ioo (0:ℝ) ε)×C→ℝ,∀z,H.actualOrbitProjection (j z.1 (h z,z.2))=b (z.1,P.eval (-(h z)) z.2))

private theorem pure_future_open (H:ClassificationInput (M:=M) (S:=S)):
    IsOpen (chronoFuture H.g H.timeDirection H.saturatedEnd):=by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨q,hq,clock⟩
  exact Filter.mem_of_superset ((chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction q).mem_nhds clock) (fun x hx=>⟨q,hq,hx⟩)

private theorem ordinary_observer_in_the_chosen_source_clock
    (H:ClassificationInput (M:=M) (S:=S))(up:Bool)(p:M)(k:TVec p)
    (hz:H.g p k k=0)(hk:(if up then H else H.horizonTimeReverse).g p k
        ((if up then H else H.horizonTimeReverse).timeDirection p)<0):
    FutureCausal H.g H.timeDirection p (orientedStationaryTime up 1 • k):=by
  cases up
  · change H.g p k (-(H.timeDirection p))<0 at hk
    change FutureCausal H.g H.timeDirection p ((-1:ℝ) • k)
    rw [neg_one_smul]
    exact ⟨by simpa only [map_neg,neg_apply,neg_neg] using hz.le,
      by simpa only [map_neg,neg_apply] using hk⟩
  · change FutureCausal H.g H.timeDirection p ((1:ℝ) • k)
    rw [one_smul]
    exact ⟨hz.le,hk⟩

private theorem the_native_ordinary_mark_is_unique_at_its_own_physical_point {H:ClassificationInput (M:=M) (S:=S)} (x y:ActualS1OriginalLabel H)
    (o:x.point∈H.Hplus ∨ x.point∈H.Hminus)(eq:x.point=y.point):x=y:=by
  have gx:=H.actualS1_each_true_ordinary_label_is_full_exterior_germ o x rfl
  have gy:=H.actualS1_each_true_ordinary_label_is_full_exterior_germ o y eq.symm
  have same:x.germ=y.germ:=gx.trans gy.symm
  cases x;cases y;cases eq;cases same;rfl

/-- For a pure finite component of the actual R20 section, construct one
native unbounded material clock, its original transverse exponential, and a
single true height of that same section on a full positive collar, uniformly
isolated from the other crossings in the same original physical clock.
Its quotient is the reference projection AFTER the moving angular recut.
Every actual nearby point of the section lies on that graph even after an arbitrary shrink of radius and of the angular neighbourhood. -/
private theorem retain_original_recut_with_its_signed_spacetime_inverses
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus))
    (Keep:(ch:ChartedSpace (ℝ×ℝ) ↥c.val)→(P:StationaryFlow ↥c.val)→(u:↥c.val→ℝ)→
      (V:ℝ×↥c.val→M)→((w:ℝ×↥c.val)→TVec (V w))→Prop)
    (seed:∃ ch P u V N,Keep ch P u V N ∧ OriginalPhysicalOrdinaryTubeForItsRegisteredReference R c up ch P u V N):
    let C:=c.val;let Q:=if up then H else H.horizonTimeReverse;let q:=fun y:C=>y.val.val.point
    ∃(chart:ChartedSpace (ℝ×ℝ) C)(P:StationaryFlow C)(u:C→ℝ)(V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w)),
      Keep chart P u V N ∧
      letI :ChartedSpace (ℝ×ℝ) C:=chart
      let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let D:=fun w=>mfderiv A STModel V w
      IsManifold I ∞ C ∧ ContMDiff I RModel ∞ u ∧ (∃B:ℝ,∀y,|u y|≤B) ∧ (∀y,V (u y,y)=q y) ∧
      ContMDiff A I ∞ (fun z:ℝ×C=>P.eval z.1 z.2) ∧ ContMDiff A STModel ∞ V ∧ (∀w,Injective (D w)) ∧
      (∀w a b,Q.g (V w) (D w a) (D w b)=H.actualOrdinarySectionForm q w.2 a.2 b.2) ∧
      NativePureAngleAreaAndItsMovingJacobian H q P ∧
      (∀y:C,let E:=ℝ×(ℝ×ℝ);let e:=chartAt (ℝ×ℝ) y
            let K:=fun w:E×ℝ=>Q.actualExpBase (V (w.2,e.symm w.1.2),w.1.1 • N (w.2,e.symm w.1.2))
            NativeFiniteLabelMaterialSign R y.val K (((0:ℝ),e y),u y) ((0:E),1) (orientedStationaryTime up 1)) ∧
      (∀y,Q.actualExpBase (V (u y,y),(0:ℝ) • N (u y,y))=q y) ∧
      (∀t y,∃G:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,((0:ℝ),(t,y))∈G.source ∧
        (fun z:ℝ×(ℝ×C)=>Q.actualExpBase (V z.2,z.1 • N z.2))=ᶠ[𝓝 ((0:ℝ),(t,y))]G) ∧
      (∃d>0,∀r∈Ioo (-d) d,∀y:C,
        let J:=fun z:ℝ×(ℝ×C)=>Q.actualExpBase (V z.2,z.1 • N z.2)
        ∃U:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,
          (r,0,y)∈U.source ∧ EqOn J U U.source ∧
          (∀z∈U.source,ContMDiffAt (RModel.prod A) STModel ∞ J z ∧
            ContMDiffAt STModel (RModel.prod A) ∞ U.symm (J z))) ∧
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
  obtain ⟨ch,P,u,V,N,preserve,man,us,ub,edge,ps,vs,rank,metric,pos,fut,normal,motion,side,ε,ep,j,read,sh,fac⟩:=seed
  letI :ChartedSpace (ℝ×ℝ) ↥C:=ch
  letI :IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C:=man
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨l,lc⟩:=c.property
  have compact:IsCompact C:=by change IsCompact c.val;rw [←lc];exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
  letI :CompactSpace ↥C:=isCompact_iff_compactSpace.mp compact
  let I:=𝓘(ℝ,ℝ×ℝ);let E:=ℝ×(ℝ×ℝ);let A:=RModel.prod I
  let J:=fun (r:ℝ)(w:ℝ×C)=>Q.actualExpBase (V w,r • N w)
  let γ:=H.actualOrdinarySectionForm q
  have axis(t:ℝ)(y:C):=(original_material_time_and_screen_give_a_real_local_inverse_and_the_exact_Gaussian_null_row_of_the_same_stationarily_transported_physical_exponential Q V γ N t y vs rank metric pos fut normal).2
  obtain ⟨δs,δpos,δroom⟩:=
    the_actual_compact_ordinary_angular_screen_and_its_inward_normal_give_one_uniform_signed_width_with_genuine_smooth_material_chart_inverses_near_every_zero_time_reference_point Q V γ N vs rank metric pos fut normal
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
      K a=q y ∧ ContMDiffAt 𝓘(ℝ,E×ℝ) STModel ∞ K a ∧ k≠0 ∧ H.g (K a) k k=0 ∧ FutureCausal H.g H.timeDirection (K a) (orientedStationaryTime up 1 • k):=by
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
    have ck:Q.g (K a) k (Q.timeDirection (K a))<0:=by
      rw [show k=D x i from dk,show K a=p from v0]
      exact written.2.2.2.1
    exact ⟨axisEq,ks,fun eq=>nz (dk.symm.trans eq),original,ordinary_observer_in_the_chosen_source_clock H up (K a) k original ck⟩
  have price(y:C):let e:=chartAt (ℝ×ℝ) y
      let K:=fun w:E×ℝ=>J w.1.1 (w.2,e.symm w.1.2)
      NativeFiniteLabelMaterialSign R y.val K (((0:ℝ),e y),u y) ((0:E),1) (orientedStationaryTime up 1):=by
    intro e K
    exact every_finite_old_section_label_with_a_genuine_oriented_material_time_column_has_one_entire_original_room_where_its_true_section_conormal_has_both_actual_signs R y.val K (((0:ℝ),e y),u y) ((0:E),1) (orientedStationaryTime up 1) (localRooms y).1 (localRooms y).2.1 (localRooms y).2.2.2.2
  have move(t:ℝ)(a:C):V (t,P.eval t a)=H.flow.eval (orientedStationaryTime up t) (V (0,a)):=by
    have he:=congrArg Prod.fst (motion t (0,a))
    change H.flow.eval (orientedStationaryTime up t) (V (0,a))=V (0+t,P.eval t a) at he
    simpa only [zero_add] using he.symm
  have gm:∀w a b,H.g (V w) (mfderiv A STModel V w a) (mfderiv A STModel V w b)=γ w.2 a.2 b.2:=by rw [←gQ];exact metric
  have area:=the_actual_original_positive_screen_gives_the_same_finite_area_and_its_pointwise_isometries_in_all_true_moving_label_rooms R c P (orientedStationaryTime up) u V us vs ps edge gm pos move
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
  obtain ⟨d,dp,η,hp,h,h0,cross,native⟩:=the_same_original_section_in_its_genuine_ordinary_clock_rooms_has_one_actual_positive_height_and_one_uniform_uniqueness_strip_over_the_whole_marked_native_component R (fun y:C=>y.val) J u us.continuous orig zero sides (fun y=>⟨(localRooms y).2.1,(localRooms y).2.2.1,(localRooms y).2.2.2.1⟩)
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
  refine ⟨ch,P,u,V,N,preserve,man,us,ub,edge,ps,vs,rank,metric,area,price,zero,nativeTube,⟨δs,δpos,δroom⟩,ε,ep,min d ε,lt_min dp ep,min_le_right _ _,η,hp,j,h,read,sh,h0,native,side,?_,final⟩
  intro y
  exact a_genuine_signed_spacetime_inverse_at_an_original_mark_and_uniqueness_in_the_true_material_clock_exhaust_every_nearby_point_of_the_physical_section_by_its_positive_recut H.outside R.sectionSet (fun w:ℝ×(ℝ×C)=>J w.1 w.2) u us.continuous h ε (min d ε) η ep (lt_min dp ep) hp j read (fun r hr y=>(final r hr y).2.2.1) y (q y) (zero y) (nativeTube (u y) y) (side (u y) y)

/-- A pure finite component of the actual R20 section has a genuine source
packet together with its physical four-dimensional inverses. The packet
has its original angular domain, moving angle, old time graph and zero-time
reference. Every sufficiently thin positive old graph, not just a selection
of its points, lies in the given neighbourhood of its *separated* label.
The receiving radius and angle will therefore be read in this very same
physical chart, before any conclusion about the global number of branches. -/
theorem a_specified_ordinary_material_tube_with_its_retained_prices_produces_a_counting_reference_on_that_same_clock_and_exponential_with_all_original_separated_ownership
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus))
    (Keep:(ch:ChartedSpace (ℝ×ℝ) ↥c.val)→(P:StationaryFlow ↥c.val)→(u:↥c.val→ℝ)→
      (V:ℝ×↥c.val→M)→((w:ℝ×↥c.val)→TVec (V w))→Prop)
    (seed:∃ ch P u V N,Keep ch P u V N ∧ OriginalPhysicalOrdinaryTubeForItsRegisteredReference R c up ch P u V N):
    let C:=c.val;let Q:=if up then H else H.horizonTimeReverse
    let q:=fun y:C=>y.val.val.point
    ∃(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace (ℝ×ℝ) C)(u:C→ℝ)
      (V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w))(ε:ℝ),
      Keep ch D.P u V N ∧
      letI :ChartedSpace (ℝ×ℝ) C:=ch
      let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let I4:=RModel.prod A
      let J:=fun z:ℝ×(ℝ×C)=>Q.actualExpBase (V z.2,z.1 • N z.2)
      0<ε ∧ D.a≤ε ∧ IsManifold I ∞ C ∧ ContMDiff A I ∞ (fun w:ℝ×C=>D.P.eval w.1 w.2) ∧
      ContMDiff I RModel ∞ u ∧ ContMDiff A STModel ∞ V ∧ (∀y,V (u y,y)=q y) ∧
      (∀x:↥(Ioo (0:ℝ) D.a)×C,∃hx:J (x.1.val,(0,x.2))∈H.outside,
        D.b x=H.actualOrbitProjection ⟨J (x.1.val,(0,x.2)),hx⟩) ∧
      (∀x:↥(Ioo (0:ℝ) D.a)×C,(D.g x).val=J (x.1.val,(D.h (x.1.val,x.2),x.2))) ∧
      (∀r∈Ioo (0:ℝ) ε,∀w,J (r,w)∈H.outside) ∧
      (∀r∈Ioo (0:ℝ) ε,∀s w,J (r,(w.1+s,D.P.eval s w.2))=
        H.flow.eval (orientedStationaryTime up s) (J (r,w))) ∧
      (∃d>0,∀r∈Ioo (-d) d,∀y:C,∃U:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,
        (r,0,y)∈U.source ∧ EqOn J U U.source ∧
        (∀z∈U.source,ContMDiffAt I4 STModel ∞ J z ∧ ContMDiffAt STModel I4 ∞ U.symm (J z))) ∧
      (∀y:C,D.h (0,y)=u y ∧ ContinuousWithinAt D.h (Ici (0:ℝ)×ˢ(univ:Set C)) (0,y) ∧
        (let e:=chartAt (ℝ×ℝ) y;∃b:ℝ×(ℝ×ℝ)→ℝ,b (0,e y)=u y ∧ ContDiffAt ℝ ∞ b (0,e y) ∧
          ∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→D.h z=b (z.1,e z.2))) ∧
      NativePureAngleAreaAndItsMovingJacobian H q D.P ∧
      (∀y:C,let E:=ℝ×(ℝ×ℝ);let e:=chartAt (ℝ×ℝ) y
            let K:=fun w:E×ℝ=>J (w.1.1,(w.2,e.symm w.1.2))
            NativeFiniteLabelMaterialSign R y.val K (((0:ℝ),e y),u y) ((0:E),1) (orientedStationaryTime up 1)) ∧
      (∃s>0,s≤D.use ∧ InjOn D.g {z|z.1.val<s}) ∧
      ∀(B:∀x∈H.outside,OriginalLocalExteriorBranchPair H.outside x)
       (W:Set (ActualS1OriginalLabel H)),IsOpen W→(∀y:C,y.val.val∈W)→
        ∃d>0,d≤D.use ∧ ∀x:↥(Ioo (0:ℝ) D.a)×C,x.1.val<d→
          originalActualExteriorCanonicalInterior H.outside B (D.g x)∈W:=by
  classical
  intro C Q q
  obtain ⟨ch,P,u,V,N,preserve,man,us,_,edge,ps,vs,rank,metric,area,price,axis,native,signed,ε,ep,δ,dp,de,η,ηp,j,h,read,sh,h0,rooms,side,served,cross⟩:=
    retain_original_recut_with_its_signed_spacetime_inverses R c up ord Keep seed
  letI:ChartedSpace (ℝ×ℝ) C:=ch
  letI:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C:=man
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨l,lc⟩:=c.property
  have compact:IsCompact C:=by
    change IsCompact c.val
    rw [←lc]
    exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
  letI:CompactSpace ↥C:=isCompact_iff_compactSpace.mp compact
  let s : ℝ ≃ₜ ℝ :=
    { toFun := orientedStationaryTime up
      invFun := orientedStationaryTime up
      left_inv := by intro t; cases up <;> simp [orientedStationaryTime]
      right_inv := by intro t; cases up <;> simp [orientedStationaryTime]
      continuous_toFun := stationary_oriented_time_continuous up
      continuous_invFun := stationary_oriented_time_continuous up }
  let J:=fun z:ℝ×(ℝ×C)=>Q.actualExpBase (V z.2,z.1 • N z.2)
  obtain ⟨hc,k,kp,rel,levels⟩:=genuine_smooth_positive_angular_recuts_on_a_compact_real_marked_level_give_one_uniform_continuous_open_collar_and_the_same_continuous_physical_boundary_values h u us.continuous h0 rooms
  let v:=min δ k
  have vp:0<v:=lt_min dp kp
  have levels'(r:ℝ)(m:r∈Ioo (0:ℝ) v):Continuous (fun y:C=>h (r,y)):=levels r ⟨m.1,m.2.trans_le (min_le_right _ _)⟩
  have hit(r:↥(Ioo (0:ℝ) ε))(m:r.val<v)(y:C):j r (h (r.val,y),y)∈R.sectionSet ∧ H.actualOrbitProjection (j r (h (r.val,y),y))=H.actualOrbitProjection (j r (0,P.eval (-(h (r.val,y))) y)):=by
    have hx:=cross r (m.trans_le (min_le_left _ _)) y
    exact ⟨hx.2.1,hx.2.2.2⟩
  have motion(r:↥(Ioo (0:ℝ) ε))(t:ℝ)(y:C):(j r (t,P.eval t y)).val=H.flow.eval (s t) (j r (0,y)).val:=by
    change (j r (t,P.eval t y)).val = H.flow.eval (orientedStationaryTime up t) (j r (0,y)).val
    simpa only [zero_add] using sh r t (0,y)
  obtain ⟨a,ap,ae,r,rr,bc,branches,esc,shelf⟩:=
    one_positive_original_section_recut_and_its_material_tube_produce_uniform_escape_and_compact_inverse_shelves_for_the_same_locally_invertible_physical_reference R (fun y:C=>y.val) P ps.continuous s J u h h0 axis native hc ε v ep vp j read motion levels' hit
  let use:=min r v
  have upos:0<use:=lt_min rr.1 vp
  have ua:use≤a:=(min_le_left _ _).trans rr.2
  let X:=↥(Ioo (0:ℝ) a)×C
  let get:=fun t:↥(Ioo (0:ℝ) a)=>(⟨t.val,t.property.1,t.property.2.trans_le ae⟩:Ioo (0:ℝ) ε)
  let g:=fun x:X=>j (get x.1) (h (x.1.val,x.2),x.2)
  let b:=fun x:X=>H.actualOrbitProjection (j (get x.1) (0,x.2))
  have source:∀y:C,∀v'>0,∀ᶠ k':ActualS1OriginalLabel H in 𝓝 y.val.val,
      ∀p:H.outside,k'.point=p.val→p∈R.sectionSet→∃x:X,x.1.val<v' ∧ x.1.val<use ∧ g x=p:=by
    intro y v' hp
    have atP:Tendsto (OriginalExteriorSideGerm.point:ActualS1OriginalLabel H→M)
        (𝓝 y.val.val) (𝓝 y.val.val.point):=OriginalExteriorSideGerm.point_continuous.continuousAt
    filter_upwards [atP.eventually (served y univ univ_mem (min v' use) (lt_min hp upos))] with k' near
    intro p eq cut
    obtain ⟨r',short,_,z,_,w⟩:=near (eq.symm ▸ p.property) (by simpa only [eq] using cut)
    have hu:r'.val<use:=short.trans_le (min_le_right _ _)
    let x:X:=(⟨r'.val,r'.property.1,hu.trans_le ua⟩,z)
    exact ⟨x,short.trans_le (min_le_left _ _),hu,Subtype.ext (w.trans eq)⟩
  let packet:PhysicalReferenceForOneOriginalMark R c:=⟨a,use,upos,ua,P,h,g,b,
    fun x m=>hit (get x.1) (m.trans_le (min_le_right _ _)) x.2,source,bc,branches,by
      intro K kc
      obtain ⟨t,ht,miss⟩:=esc K kc
      let w:=min t (use/2)
      exact ⟨w,⟨lt_min ht.1 (half_pos upos),(min_le_right _ _).trans_lt (half_lt_self upos)⟩,
        fun x hx=>miss x (hx.trans_le (min_le_left _ _))⟩,
    fun x hx K kc empty=>shelf x (hx.trans_le (min_le_left _ _)) K kc empty⟩
  have inj:Injective q:=by
    intro x y eq
    apply Subtype.ext;apply Subtype.ext
    have o:q x∈H.Hplus ∨ q x∈H.Hminus:=by
      have hn:=ord x.val x.property
      cases up
      · exact Or.inr hn
      · exact Or.inl hn
    exact the_native_ordinary_mark_is_unique_at_its_own_physical_point x.val.val y.val.val o eq
  have o(y:C):J (0,(h (0,y),y))=q y:=by rw [h0 y];exact axis y
  have nt(y:C):∃G:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,((0:ℝ),(h (0,y),y))∈G.source ∧ J=ᶠ[𝓝 ((0:ℝ),(h (0,y),y))]G:=native _ _
  obtain ⟨s₁,hs₁,emb,marks⟩:=a_compact_native_positive_graph_with_distinct_real_boundary_marks_and_its_own_spacetime_inverses_embeds_one_whole_closed_source_shelf J h q inj o hc use upos (fun z zp zr=>rel z zp (zr.trans_le ((min_le_right r v).trans (min_le_right δ k)))) nt
  have thin:∃s>0,s≤use ∧ InjOn g {z|z.1.val<s}:=by
    refine ⟨s₁,hs₁.1,hs₁.2.le,?_⟩
    intro x hx z hz eq
    let V₁:=↥(Icc (0:ℝ) s₁)×↥C
    let X₁:V₁:=(⟨x.1.val,x.1.property.1.le,le_of_lt hx⟩,x.2)
    let Z₁:V₁:=(⟨z.1.val,z.1.property.1.le,le_of_lt hz⟩,z.2)
    have ab:X₁=Z₁:=emb.injective (show J (x.1.val,(h (x.1.val,x.2),x.2))=J (z.1.val,(h (z.1.val,z.2),z.2)) from
      (read (get x.1) _).symm.trans ((congrArg (fun w:H.outside=>w.val) eq).trans (read (get z.1) _)))
    exact Prod.ext (Subtype.ext (congrArg (fun w:V₁=>w.1.val) ab)) (congrArg (fun w:V₁=>w.2) ab)
  refine ⟨packet,ch,u,V,N,ε,preserve,ep,ae,man,ps,us,vs,edge,?_,?_,?_,?_,signed,fun y=>⟨h0 y,hc y,rooms y⟩,area,price,thin,?_⟩
  · intro x
    have eq:(j (get x.1) (0,x.2)).val=J (x.1.val,(0,x.2)):=read _ _
    have hx:J (x.1.val,(0,x.2))∈H.outside:=eq ▸ (j (get x.1) (0,x.2)).property
    refine ⟨hx,congrArg H.actualOrbitProjection (Subtype.ext eq)⟩
  · intro x
    exact read _ _
  · intro r' hr w
    have eq:(j ⟨r',hr⟩ w).val=J (r',w):=read _ _
    change J (r',w)∈H.outside
    rw [←eq]
    exact (j ⟨r',hr⟩ w).property
  · intro r' hr t w
    exact (read ⟨r',hr⟩ _).symm.trans ((sh ⟨r',hr⟩ t w).trans (congrArg (H.flow.eval _) (read ⟨r',hr⟩ w)))
  · intro B W opened includes
    let G:ℝ×C→H.actualOutsideOpen:=fun z=>if o:z.1∈Ioo (0:ℝ) a then g (⟨z.1,o⟩,z.2) else j ⟨ε/2,half_pos ep,half_lt_self ep⟩ (0,z.2)
    have Greads(x:X):G (x.1.val,x.2)=g x:=by
      change (if o:x.1.val∈Ioo (0:ℝ) a then (g (⟨x.1.val,o⟩,x.2):H.actualOutsideOpen) else j ⟨ε/2,half_pos ep,half_lt_self ep⟩ (0,x.2))=g x
      exact dif_pos x.1.property
    have label(y:C):(y.val.val).germ=𝓝[H.outside] (q y):=by
      have ordinary:q y∈H.Hplus ∨ q y∈H.Hminus:=by
        have m:=ord y.val y.property
        cases up
        · exact Or.inr m
        · exact Or.inl m
      exact H.actualS1_each_true_ordinary_label_is_full_exterior_germ ordinary y.val.val rfl
    have near(y:C):
        let F:=𝓝[{z:ℝ×C|0<z.1}] ((0:ℝ),y)
        Tendsto (fun z=>(G z).val) F (𝓝 (q y)) ∧ ∀ᶠ z in F,(G z).val∈H.outside:=by
      intro F
      let z:ℝ×C:=(0,y);let k:ℝ×C→ℝ×(ℝ×C):=fun w=>(w.1,(h w,w.2))
      have mono:F≤ 𝓝[Ici (0:ℝ)×ˢ(univ:Set C)] z:=nhdsWithin_mono z (fun (w:ℝ×C) (hp:0<w.1)=>⟨(show 0≤w.1 from hp.le),mem_univ _⟩)
      have w₀:Tendsto k F (𝓝 ((0:ℝ),(u y,y))):=by
        have L:Tendsto h F (𝓝 (h z)):=(hc y).tendsto.mono_left mono
        have first:Tendsto Prod.fst F (𝓝 (0:ℝ)):=continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have last:Tendsto Prod.snd F (𝓝 y):=continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [show h z=u y from h0 y] at L
        exact first.prodMk_nhds (L.prodMk_nhds last)
      obtain ⟨U,inside,eq⟩:=native (u y) y
      have jc:ContinuousAt J ((0:ℝ),(u y,y)):=(U.continuousAt inside).congr eq.symm
      have base:J (0,(u y,y))=q y:=axis y
      have jlim:Tendsto (J∘k) F (𝓝 (q y)):=by
        simpa only [base] using jc.tendsto.comp w₀
      have positive:∀ᶠ w:ℝ×C in F,0<w.1:=self_mem_nhdsWithin
      have below:∀ᶠ w:ℝ×C in F,w.1<a:=by
        have os:IsOpen {w:ℝ×C|w.1<a}:=isOpen_lt continuous_fst continuous_const
        exact nhdsWithin_le_nhds (os.mem_nhds ap)
      refine ⟨jlim.congr' ?_,Eventually.of_forall (fun w=>(G w).property)⟩
      filter_upwards [positive,below] with w wp small
      have ok:w.1∈Ioo (0:ℝ) a:=⟨wp,small⟩
      change J (w.1,(h w,w.2))=(if o:w.1∈Ioo (0:ℝ) a then g (⟨w.1,o⟩,w.2) else _).val
      rw [dif_pos ok]
      exact (read (get (⟨w.1,ok⟩:Ioo (0:ℝ) a)) (h w,w.2)).symm
    obtain ⟨w,wp,lower⟩:=one_physical_compact_marked_angle_set_enters_its_own_separated_counting_window_at_every_sufficiently_small_positive_radius
      H B (univ:Set C) isCompact_univ (fun y:C=>y.val.val) (fun _=>H.outside) G W opened
      (fun y _=>includes y) (fun y _=>label y) (fun y _=>near y)
    refine ⟨min w use,lt_min wp upos,min_le_right _ _,?_⟩
    intro x hx
    have main:=lower x.1.val ⟨x.1.property.1,hx.trans_le (min_le_left _ _)⟩ x.2 (mem_univ _)
    have ok:x.1.val∈Ioo (0:ℝ) a:=x.1.property
    change originalActualExteriorCanonicalInterior H.outside B (g x)∈W
    change originalActualExteriorCanonicalInterior H.outside B (G (x.1.val,x.2))∈W at main
    rw [Greads x] at main
    exact main
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_specified_ordinary_material_tube_with_its_retained_prices_produces_a_counting_reference_on_that_same_clock_and_exponential_with_all_original_separated_ownership
