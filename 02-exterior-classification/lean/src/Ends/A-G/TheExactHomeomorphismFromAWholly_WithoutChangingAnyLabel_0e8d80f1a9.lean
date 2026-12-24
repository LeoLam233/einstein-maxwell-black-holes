import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_ORDINARY_FINITE_COMPONENT_USES_ITS_OWN_UNMODIFIED_TWO_REAL_ANGLE_COORDINATES_TO_ASSEMBLE_THE_NATIVE_SMOOTH_MANIFOLD_STRUCTURE
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)

/-- The parameter map is the given homeomorphism, not a smooth identification
selected after changing either the ambient labels or their inverse reader. -/
theorem transport_the_original_positive_angle_manifold_through_the_exact_same_homeomorphism_of_its_counted_material_labels
 {C X:Type*}[TopologicalSpace C][TopologicalSpace X][ChartedSpace Ω X][IsManifold I₂ ∞ X]
 (e:C≃ₜX):
 ∃ch:ChartedSpace Ω C,letI:ChartedSpace Ω C:=ch
   IsManifold I₂ ∞ C ∧ ContMDiff I₂ I₂ ∞ e ∧ ContMDiff I₂ I₂ ∞ e.symm:=by
 classical
 let c:=fun i:X=>chartAt Ω i
 let a:=fun i:X=>e.toOpenPartialHomeomorph.trans (c i)
 have cover(y:C):∃i,y∈(a i).source:=⟨e y,mem_univ _,mem_chart_source Ω _⟩
 have sc(i:X)(v:X)(h:v∈(c i).source):ContMDiffAt I₂ I₂ ∞ (c i) v:=
   (contMDiffOn_chart (I:=I₂) (x:=i)).contMDiffAt ((c i).open_source.mem_nhds h)
 have si(i:X)(v:Ω)(h:v∈(c i).target):ContMDiffAt I₂ I₂ ∞ (c i).symm v:=
   (contMDiffOn_chart_symm (I:=I₂) (x:=i)).contMDiffAt ((c i).open_target.mem_nhds h)
 obtain ⟨ch,man,_,sel⟩:=the_native_unmodified_two_real_angle_readers_of_the_true_ordinary_finite_edge_component_give_a_manifold_structure_from_their_true_overlap_germs a cover (by
   intro i j z hz
   have pt:z∈(c i).target:=hz.1.1
   have qs:(c i).symm z∈(c j).source:=by
     have v:=hz.2.2
     change e (e.symm ((c i).symm z))∈(c j).source at v
     simpa only [e.apply_symm_apply] using v
   refine ⟨(c j)∘(c i).symm,Eventually.of_forall (fun u=>?_),contMDiffAt_iff_contDiffAt.mp ((sc j _ qs).comp z (si i _ pt))⟩
   change (c j) (e (e.symm ((c i).symm u)))=(c j) ((c i).symm u)
   rw [e.apply_symm_apply])
 letI:ChartedSpace Ω C:=ch
 letI:IsManifold I₂ ∞ C:=man
 have localData(y:C):∃i,y∈(a i).source ∧ ContMDiffAt I₂ I₂ ∞ (a i) y ∧ ContMDiffAt I₂ I₂ ∞ (a i).symm (a i y):=by
   obtain ⟨mem,i,eq⟩:=sel y
   refine ⟨i,eq ▸ mem,?_,?_⟩
   · rw [←eq]
     exact (contMDiffOn_chart (I:=I₂) (x:=y)).contMDiffAt ((chartAt Ω y).open_source.mem_nhds mem)
   · rw [←eq]
     exact (contMDiffOn_chart_symm (I:=I₂) (x:=y)).contMDiffAt ((chartAt Ω y).open_target.mem_nhds ((chartAt Ω y).map_source mem))
 refine ⟨ch,man,?_,?_⟩
 · intro y
   obtain ⟨i,h,f,_⟩:=localData y
   have hy:e y∈(c i).source:=h.2
   have g:(e:C→X)=ᶠ[𝓝 y] (c i).symm ∘ (a i):=by
     filter_upwards [(a i).open_source.eventually_mem h] with v hv
     exact ((c i).left_inv hv.2).symm
   exact ((si i _ ((c i).map_source hy)).comp y f).congr_of_eventuallyEq g
 · intro x
   obtain ⟨i,h,_,back⟩:=localData (e.symm x)
   have hx:x∈(c i).source:=by
     have hh:=h.2
     change e (e.symm x)∈(c i).source at hh
     simpa only [e.apply_symm_apply] using hh
   have ev:a i (e.symm x)=c i x:=congrArg (c i) (e.apply_symm_apply x)
   rw [ev] at back
   have g:(e.symm:X→C)=ᶠ[𝓝 x] (a i).symm ∘ (c i):=by
     filter_upwards [(c i).open_source.eventually_mem hx] with v hv
     exact congrArg e.symm ((c i).left_inv hv).symm
   exact (back.comp x (sc i x hx)).congr_of_eventuallyEq g
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.transport_the_original_positive_angle_manifold_through_the_exact_same_homeomorphism_of_its_counted_material_labels
