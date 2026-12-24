import C30RSeatEndsActualExhaustiveOrdinaryRecut
import C30RSeatEndsTrueRecutContinuity
import C30RSeatEndsCompactPhysicalReference
import C30RSeatEndsEmbeddedOneSidedRecut
import TOD4_TOD5_S1_ACTUAL_ORDINARY_HORIZON_LABEL_IS_THE_FULL_ORIGINAL_EXTERIOR_GERM_R2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem same_ordinary_native_mark {H:ClassificationInput (M:=M) (S:=S)} (x y:ActualS1OriginalLabel H)
    (o:x.point∈H.Hplus ∨ x.point∈H.Hminus)(eq:x.point=y.point):x=y:=by
  have gx:=H.actualS1_each_true_ordinary_label_is_full_exterior_germ o x rfl
  have gy:=H.actualS1_each_true_ordinary_label_is_full_exterior_germ o y eq.symm
  have same:x.germ=y.germ:=gx.trans gy.symm
  cases x;cases y;cases eq;cases same;rfl

/-- Directly on any single-sign original component of the degree-one S₁:
its genuine stationary reference has open local inverses in the same Q,
uniform escape from each actual compact, and compact truncated inverse
fibres away from the true rim. In that very presentation the recut belongs
to the same physical S₁ and its projection still factors through the genuine
moving angle map. There is no assumed compact exhaustion, named model,
sphere action, or local invertibility of the map of the recut. -/
theorem each_ordinary_finite_component_of_the_genuine_original_signed_section_produces_its_own_entered_reference_in_the_real_orbit_space_with_all_local_branches_uniform_escape_and_actual_compact_inverse_shelves
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)):
    let C:=c.val;let Q:=if up then H else H.horizonTimeReverse;let q:=fun y:C=>y.val.val.point
    ∃(chart:ChartedSpace (ℝ×ℝ) C)(P:StationaryFlow C)(u:C→ℝ)(V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w)),
      letI :ChartedSpace (ℝ×ℝ) C:=chart
      let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let D:=fun w=>mfderiv A STModel V w
      IsManifold I ∞ C ∧ ContMDiff I RModel ∞ u ∧ (∀y,V (u y,y)=q y) ∧
      ContMDiff A I ∞ (fun z:ℝ×C=>P.eval z.1 z.2) ∧ ContMDiff A STModel ∞ V ∧
      (∀w a b,Q.g (V w) (D w a) (D w b)=H.actualOrdinarySectionForm q w.2 a.2 b.2) ∧
      ∃ε>0,∃j:↥(Ioo (0:ℝ) ε)→ℝ×C→H.actualOutsideOpen,∃h:ℝ×C→ℝ,
       (∀r w,(j r w).val=Q.actualExpBase (V w,r.val • N w)) ∧
       (∀r s w,(j r (w.1+s,P.eval s w.2)).val=H.flow.eval (orientedStationaryTime up s) (j r w).val) ∧
       (∀y,h (0,y)=u y) ∧ (∀y,ContinuousWithinAt h (Ici (0:ℝ)×ˢ(univ:Set C)) (0,y)) ∧
       ∃a>0,∃ae:a≤ε,∃r₀∈Ioc (0:ℝ) a,
         let get:=fun r:↥(Ioo (0:ℝ) a)=>(⟨r.val,r.property.1,r.property.2.trans_le ae⟩:Ioo (0:ℝ) ε)
         let b:=fun z:↥(Ioo (0:ℝ) a)×C=>H.actualOrbitProjection (j (get z.1) (0,z.2))
         (∀y:C,∀O∈𝓝 y,∀a'>0,∀ᶠ p:M in 𝓝 (q y),∀m:p∈H.outside,(⟨p,m⟩:H.outside)∈R.sectionSet→
            ∃r:↥(Ioo (0:ℝ) a),r.val<a' ∧ r.val<r₀ ∧ ∃z∈O,(j (get r) (h (r.val,z),z)).val=p) ∧
         (∃d:ℝ,∃f:d∈Ioo (0:ℝ) r₀,
           let sheet:=fun z:↥(Icc (0:ℝ) d)×C=>Q.actualExpBase
             (V (h (z.1.val,z.2),z.2),z.1.val • N (h (z.1.val,z.2),z.2))
           Topology.IsClosedEmbedding sheet ∧ ∀y:C,sheet (⟨0,le_rfl,f.1.le⟩,y)=q y) ∧
         Continuous b ∧ (∀x,∃G:OpenPartialHomeomorph (↥(Ioo (0:ℝ) a)×C) (OrbitSpace H.flow H.outside),
           x∈G.source ∧ b x∈G.target ∧ ∀z,G z=b z) ∧
         (∀r:↥(Ioo (0:ℝ) a),r.val<r₀→∀y:C,j (get r) (h (r.val,y),y)∈R.sectionSet ∧
           H.actualOrbitProjection (j (get r) (h (r.val,y),y))=b (r,P.eval (-(h (r.val,y))) y)) ∧
         (∀K:Set (OrbitSpace H.flow H.outside),IsCompact K→∃v∈Ioo (0:ℝ) r₀,
            ∀r:↥(Ioo (0:ℝ) a),r.val<v→∀y,b (r,y)∉K) ∧
         ∀r:↥(Ioo (0:ℝ) a),r.val<r₀→∀K:Set (OrbitSpace H.flow H.outside),IsCompact K→
           (∀y,b (r,y)∉K)→IsCompact {z:ℝ×C|∃x:↥(Ioo (0:ℝ) a),z.1=x.val ∧ x.val<r.val ∧ b (x,z.2)∈K}:=by
  classical
  intro C Q q
  obtain ⟨ch,P,u,V,N,man,us,ub,edge,ps,vs,rank,metric,axis,native,ε,ep,δ,dp,de,η,ηp,j,h,read,sh,h0,rooms,side,fullSource,cross⟩:=
    the_whole_genuine_ordinary_source_rim_of_the_original_degree_one_section_is_exhausted_by_every_arbitrarily_short_positive_recut_of_its_own_single_material_collar R c up ord
  letI :ChartedSpace (ℝ×ℝ) ↥C:=ch
  letI :IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C:=man
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨l,lc⟩:=c.property
  have compact:IsCompact C:=by change IsCompact c.val;rw [←lc];exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
  letI :CompactSpace ↥C:=isCompact_iff_compactSpace.mp compact
  let s:ℝ≃ₜℝ:={ toFun:=orientedStationaryTime up,invFun:=orientedStationaryTime up,
                  left_inv:=by intro t;cases up <;> simp [orientedStationaryTime],
                  right_inv:=by intro t;cases up <;> simp [orientedStationaryTime],
                  continuous_toFun:=stationary_oriented_time_continuous up,
                  continuous_invFun:=stationary_oriented_time_continuous up }
  let J:=fun z:ℝ×(ℝ×C)=>Q.actualExpBase (V z.2,z.1 • N z.2)
  obtain ⟨cont,e,gp,rel,levels⟩:=genuine_smooth_positive_angular_recuts_on_a_compact_real_marked_level_give_one_uniform_continuous_open_collar_and_the_same_continuous_physical_boundary_values h u us.continuous h0 rooms
  let rlim:=min δ e
  have lp:0<rlim:=lt_min dp gp
  have levels'(r:ℝ)(mem:r∈Ioo (0:ℝ) rlim):Continuous (fun y:C=>h (r,y)):=levels r ⟨mem.1,mem.2.trans_le (min_le_right _ _)⟩
  have g(r:↥(Ioo (0:ℝ) ε))(small:r.val<rlim)(y:C):j r (h (r.val,y),y)∈R.sectionSet ∧ H.actualOrbitProjection (j r (h (r.val,y),y))=H.actualOrbitProjection (j r (0,P.eval (-(h (r.val,y))) y)):=by
    have v:=cross r (small.trans_le (min_le_left _ _)) y
    exact ⟨v.2.1,v.2.2.2⟩
  have motion(r:↥(Ioo (0:ℝ) ε))(t:ℝ)(y:C):(j r (t,P.eval t y)).val=H.flow.eval (s t) (j r (0,y)).val:=by
    change (j r (t,P.eval t y)).val=H.flow.eval (orientedStationaryTime up t) (j r (0,y)).val
    simpa only [zero_add] using sh r t (0,y)
  obtain ⟨a,ap,ae,r,rr,bc,inv,esc,shelf⟩:=one_positive_original_section_recut_and_its_material_tube_produce_uniform_escape_and_compact_inverse_shelves_for_the_same_locally_invertible_physical_reference R (fun y:C=>y.val) P ps.continuous s J u h h0 axis native cont ε rlim ep lp j read motion levels' g
  let b:=fun z:↥(Ioo (0:ℝ) a)×C=>H.actualOrbitProjection (j ⟨z.1.val,z.1.property.1,z.1.property.2.trans_le ae⟩ (0,z.2))
  let r₀:=min r rlim
  have rp:0<r₀:=lt_min rr.1 lp
  have ra:r₀≤a:=(min_le_left _ _).trans rr.2
  have inj:Injective q:=by
    intro x y eq
    apply Subtype.ext;apply Subtype.ext
    have o:q x∈H.Hplus ∨ q x∈H.Hminus:=by
      have hn:=ord x.val x.property
      cases up
      · exact Or.inr hn
      · exact Or.inl hn
    exact same_ordinary_native_mark x.val.val y.val.val o eq
  have o(y:C):J (0,(h (0,y),y))=q y:=by rw [h0 y];exact axis y
  have nt(y:C):∃G:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,((0:ℝ),(h (0,y),y))∈G.source ∧ J=ᶠ[𝓝 ((0:ℝ),(h (0,y),y))]G:=native _ _
  obtain ⟨d,dr,sheet,marks⟩:=a_compact_native_positive_graph_with_distinct_real_boundary_marks_and_its_own_spacetime_inverses_embeds_one_whole_closed_source_shelf J h q inj o cont r₀ rp (fun z zp zr=>rel z zp (zr.trans_le ((min_le_right _ _).trans (min_le_right _ _)))) nt
  refine ⟨ch,P,u,V,N,man,us,edge,ps,vs,metric,ε,ep,j,h,read,sh,h0,cont,a,ap,ae,r₀,⟨rp,ra⟩,?_,⟨d,dr,sheet,marks⟩,bc,inv,?_,?_,?_⟩
  · intro y O oy a' a'p
    filter_upwards [fullSource y O oy (min a' r₀) (lt_min a'p rp)] with p cover
    intro m mc
    obtain ⟨r,small,_,z,zO,eq⟩:=cover m mc
    have rt:r.val<r₀:=small.trans_le (min_le_right _ _)
    exact ⟨⟨r.val,r.property.1,rt.trans_le ra⟩,small.trans_le (min_le_left _ _),rt,z,zO,eq⟩
  · intro x small y
    exact g _ (small.trans_le (min_le_right _ _)) y
  · intro K kc
    obtain ⟨v,vv,miss⟩:=esc K kc
    let a':=min v (r₀/2)
    exact ⟨a',⟨lt_min vv.1 (half_pos rp),(min_le_right _ _).trans_lt (half_lt_self rp)⟩,fun x hx=>miss x (hx.trans_le (min_le_left _ _))⟩
  · intro x small K kc no
    exact shelf x (small.trans_le (min_le_left _ _)) K kc no
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_ordinary_finite_component_of_the_genuine_original_signed_section_produces_its_own_entered_reference_in_the_real_orbit_space_with_all_local_branches_uniform_escape_and_actual_compact_inverse_shelves
