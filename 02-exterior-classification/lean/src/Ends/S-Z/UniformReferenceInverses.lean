import C30RSeatEndsNativeReferenceProjection
import Mathlib.Topology.IsLocalHomeomorph
open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- A genuine inverse on the actual zero radial sheet extends, with one
common positive width over its OWN compact angle surface, to local inverses
of its true zero-clock reference in the original orbit space. Only a
four-dimensional local spacetime immersion at the zero sheet and actual
positive exterior are used; a derivative of the time-graph projection is
never assumed. -/
theorem the_actual_spacetime_inverses_at_one_compact_zero_clock_level_give_a_common_width_of_true_local_reference_branches_in_the_original_orbit_space
    {C:Type*}[TopologicalSpace C][CompactSpace C](H:ClassificationInput (M:=M) (S:=S))
    (P:StationaryFlow C)(pc:Continuous (fun w:ℝ×C=>P.eval w.1 w.2))(s:ℝ≃ₜℝ)
    (J:ℝ×(ℝ×C)→M)(R:ℝ)(Rp:0<R)
    (cut:↥(Ioo (0:ℝ) R)→ℝ×C→H.actualOutsideOpen)
    (read:∀r w,(cut r w).val=J (r.val,w))
    (flow:∀r t y,(cut r (t,P.eval t y)).val=H.flow.eval (s t) (cut r (0,y)).val)
    (native:∀y:C,∃G:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,((0:ℝ),((0:ℝ),y))∈G.source ∧
      J=ᶠ[𝓝 ((0:ℝ),((0:ℝ),y))]G):
    ∃δ>0,∃bound:δ≤R,
      let get:=fun r:↥(Ioo (0:ℝ) δ)=>(⟨r.val,r.property.1,r.property.2.trans_le bound⟩:Ioo (0:ℝ) R)
      let b:=fun z:↥(Ioo (0:ℝ) δ)×C=>H.actualOrbitProjection (cut (get z.1) (0,z.2))
      Continuous b ∧ ∀x,∃G:OpenPartialHomeomorph (↥(Ioo (0:ℝ) δ)×C) (OrbitSpace H.flow H.outside),
        x∈G.source ∧ b x∈G.target ∧ ∀z,G z=b z:=by
  classical
  let D:Set (ℝ×(ℝ×C)):={p|∃G:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,p∈G.source ∧ J=G}
  have op:IsOpen D:=isOpen_iff_mem_nhds.mpr (by
    rintro p ⟨G,hp,actual⟩
    exact mem_of_superset (G.open_source.mem_nhds hp) (fun z h=>⟨G,h,actual⟩))
  have base(y:C):((0:ℝ),((0:ℝ),y))∈D:=by
    let p:=((0:ℝ),((0:ℝ),y))
    obtain ⟨G,hp,eq⟩:=native y
    have localMap:IsLocalHomeomorphOn J {p}:=by
      apply IsLocalHomeomorphOn.mk
      rintro x (rfl: x=p)
      let U:=(interior {z|J z=G z})
      have isU:IsOpen U:=isOpen_interior
      have pU:p∈U:=mem_interior_iff_mem_nhds.mpr eq
      refine ⟨G.restr U,⟨hp,(isU.interior_eq.symm ▸ pU)⟩,?_⟩
      intro z hz
      have inU:z∈U:=interior_subset hz.2
      exact (show z∈{w|J w=G w} from interior_subset inU)
    exact localMap p (mem_singleton _)
  have all:({(0:ℝ)}:Set ℝ)×ˢ (univ:Set C)⊆(fun z:ℝ×C=>(z.1,((0:ℝ),z.2))) ⁻¹' D:=by
    rintro ⟨r,y⟩ ⟨e,_⟩;obtain rfl:r=0:=e;exact base y
  have co:Continuous (fun z:ℝ×C=>(z.1,((0:ℝ),z.2))):=by fun_prop
  obtain ⟨U,V,uo,_,uz,cv,inc⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ (op.preimage co) all
  obtain ⟨ε,ep,hit⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (uz (mem_singleton (0:ℝ))))
  let δ:=min ε R
  have dp:0<δ:=lt_min ep Rp
  have bound:δ≤R:=min_le_right _ _
  let X:=↥(Ioo (0:ℝ) δ)×C
  let get:=fun r:↥(Ioo (0:ℝ) δ)=>(⟨r.val,r.property.1,r.property.2.trans_le bound⟩:Ioo (0:ℝ) R)
  let incl:=fun w:ℝ×X=>(w.2.1.val,(w.1,w.2.2))
  let j:=fun w:ℝ×X=>cut (get w.2.1) (w.1,w.2.2)
  let D₀:=H.actualOutsideOpen
  have exactRead:(Subtype.val:D₀→M)∘j=J∘incl:=funext (fun w=>read (get w.2.1) (w.1,w.2.2))
  let swap: (ℝ×(ℝ×C))≃ₜ(ℝ×(ℝ×C)) :=
    {toFun:=fun z=>(z.2.1,(z.1,z.2.2)),invFun:=fun z=>(z.2.1,(z.1,z.2.2)),
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,continuous_toFun:=by fun_prop,continuous_invFun:=by fun_prop}
  have inR:Topology.IsOpenEmbedding (Subtype.val:↥(Ioo (0:ℝ) δ)→ℝ):=isOpen_Ioo.isOpenEmbedding_subtypeVal
  have ie:Topology.IsOpenEmbedding incl:=swap.isOpenEmbedding.comp (Topology.IsOpenEmbedding.id.prodMap (inR.prodMap Topology.IsOpenEmbedding.id))
  have atZero(x:X):incl (0,x)∈D:=by
    have r:x.1.val∈U:=hit (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos x.1.property.1];exact x.1.property.2.trans_le (min_le_left _ _))
    exact inc (show (x.1.val,x.2)∈U×ˢV from ⟨r,cv (mem_univ x.2)⟩)
  have js(x:X):IsLocalHomeomorphOn j {((0:ℝ),x)}:=by
    let a:ℝ×X:=(0,x)
    have z:IsLocalHomeomorphOn J D:=fun p hp=>hp
    have k:IsLocalHomeomorphOn ((Subtype.val:D₀→M)∘j) {a}:=by
      rw [exactRead]
      apply z.comp (ie.isLocalHomeomorph.isLocalHomeomorphOn)
      rintro w (rfl:w=a);exact atZero x
    have out:Topology.IsOpenEmbedding (Subtype.val:D₀→M):=H.actualOutsideOpen.isOpen.isOpenEmbedding_subtypeVal
    apply k.of_comp_left (out.isLocalHomeomorph.isLocalHomeomorphOn)
    intro w hw
    have atW:ContinuousAt (fun z:ℝ×X=>(j z).val) w:=k.continuousAt hw
    exact tendsto_subtype_rng.mpr atW
  let A:StationaryFlow X:={eval:=fun t x=>(x.1,P.eval t x.2),zero:=fun x=>Prod.ext rfl (P.zero x.2),add:=fun t u x=>Prod.ext rfl (P.add t u x.2)}
  have am:Continuous (fun w:ℝ×X=>A.eval w.1 w.2):=(continuous_fst.comp continuous_snd).prodMk (pc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have jc:Continuous (fun x:X=>j (0,x)):=by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ContinuousAt.comp (f:=fun v:X=>((0:ℝ),v)) (g:=j) (x:=x) ((js x).continuousAt (mem_singleton _)) (continuousAt_const.prodMk continuousAt_id)
  have inv:=quotienting_the_genuine_locally_invertible_material_spacetime_tube_by_its_original_stationary_flow_produces_all_true_zero_time_reference_inverses H j A s am (fun t x=>flow (get x.1) t x.2) jc (fun x=>by
    obtain ⟨G,gx,eq⟩:=js x (0,x) (mem_singleton _)
    exact ⟨G,gx,fun z _=>congrFun eq.symm z⟩)
  let b:=fun z:X=>H.actualOrbitProjection (j (0,z))
  have bc:Continuous b:=by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨G,gx,_,f⟩:=inv x
    exact (G.continuousAt gx).congr (Eventually.of_forall f)
  exact ⟨δ,dp,bound,bc,inv⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_spacetime_inverses_at_one_compact_zero_clock_level_give_a_common_width_of_true_local_reference_branches_in_the_original_orbit_space
