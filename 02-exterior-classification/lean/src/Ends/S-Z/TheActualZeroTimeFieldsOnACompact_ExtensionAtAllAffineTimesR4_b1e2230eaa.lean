import Mathlib.Geometry.Manifold.PartitionOfUnity
namespace EMClassification.C30RSeatEnds
open Set Filter Topology Function
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RC" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) PC)
local notation "RRC" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) RC)
variable {C F:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]
 [CompactSpace C][T2Space C][NormedAddCommGroup F][NormedSpace ℝ F]

/-- Match the literal values (not just the derivatives or gauges) in a common
positive collar of a compact angular face. No compatibility of any two
artificial continuations on the negative side is required. -/
theorem one_compact_angular_face_has_a_common_signed_radius_and_a_single_smooth_extension_of_all_its_actual_positive_zero_time_fields
 (f:ℝ×C→F)(loc:∀y:C,∃(U:Set (ℝ×C))(b:ℝ×C→F),IsOpen U ∧ ((0:ℝ),y)∈U ∧
    ContMDiffOn RC 𝓘(ℝ,F) ∞ b U ∧ ∀z∈U,0<z.1→b z=f z):
 ∃w>0,∃g:ℝ×C→F,ContMDiff RC 𝓘(ℝ,F) ∞ g ∧ ∀r∈Ioo (0:ℝ) w,∀y,g (r,y)=f (r,y):=by
 classical
 choose U b uo center reg read using loc
 let V:=⋃y:C,U y
 have vo:IsOpen V:=isOpen_iUnion uo
 have inside:({(0:ℝ)}:Set ℝ)×ˢ(univ:Set C)⊆V:=by
   rintro ⟨r,y⟩ ⟨hr,_⟩
   have eq:r=0:=hr;subst r;exact mem_iUnion_of_mem y (center y)
 obtain ⟨I,J,io,_,zero,all,tube⟩:=generalized_tube_lemma isCompact_singleton (isCompact_univ (X:=C)) vo inside
 obtain ⟨a,ap,ball⟩:=Metric.mem_nhds_iff.mp (io.mem_nhds (zero (mem_singleton (0:ℝ))))
 let w:=a/2
 have wp:0<w:=half_pos ap
 let K:Set (ℝ×C):=Prod.fst ⁻¹' Icc (0:ℝ) w
 have kc:IsClosed K:=isClosed_Icc.preimage continuous_fst
 have ks:K⊆V:=by
   rintro ⟨r,y⟩ hr
   have h:r∈Icc (0:ℝ) w:=hr
   have ha:r<a:=h.2.trans_lt (half_lt_self ap)
   exact tube ⟨ball (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg h.1] using ha),all (mem_univ y)⟩
 let t:=fun z:ℝ×C=>if 0<z.1 ∧ z.1≤w then ({f z}:Set F) else univ
 have cv:∀z,Convex ℝ (t z):=by
   intro z
   dsimp only [t]
   split
   · exact convex_singleton (𝕜:=ℝ) (f z)
   · exact convex_univ
 have l:∀x:ℝ×C,∃W∈𝓝 x,∃g:ℝ×C→F,ContMDiffOn RC 𝓘(ℝ,F) ∞ g W ∧ ∀z∈W,g z∈t z:=by
   intro x
   by_cases hx:x∈K
   · obtain ⟨i,hi⟩:=mem_iUnion.mp (ks hx)
     refine ⟨U i,(uo i).mem_nhds hi,b i,reg i,?_⟩
     intro z hz
     by_cases h:0<z.1 ∧ z.1≤w
     · simpa only [t,if_pos h,mem_singleton_iff] using read i z hz h.1
     · simp [t,h]
   · refine ⟨Kᶜ,kc.isOpen_compl.mem_nhds hx,fun _=>0,contMDiffOn_const,?_⟩
     intro z hz
     have h:¬(0<z.1 ∧ z.1≤w):=fun h=>hz (show z.1∈Icc (0:ℝ) w from ⟨h.1.le,h.2⟩)
     simp [t,h]
 obtain ⟨g,keep⟩:=exists_contMDiffMap_forall_mem_convex_of_local RC cv l
 exact ⟨w,wp,g,g.contMDiff,fun r hr y=>by simpa only [t,if_pos (show 0<r ∧ r≤w from ⟨hr.1,hr.2.le⟩),mem_singleton_iff] using keep (r,y)⟩

/-- Transport a single zero-time choice with the actual stationary angular motion.
This gives an *exact* period even for the signed extension: uniform estimates
in the long Gaussian affine time do not rely on a globally bounded slice clock. -/
theorem the_actual_compact_stationary_angular_motion_extends_all_original_zero_time_potential_representatives_with_a_true_global_period_on_the_whole_signed_cylinder
 (f:ℝ×(ℝ×C)→F)(P:ℝ×C→C)(sm:ContMDiff RC PC ∞ P)(T δ:ℝ)(dp:0<δ)
 (period:∀v y,P (-(v+T),y)=P (-v,y))
 (read:∀r∈Ioo (0:ℝ) δ,∀v y,f (r,(0,P (-v,y)))=f (r,(v,y)))
 (loc:∀y:C,∃(U:Set (ℝ×C))(b:ℝ×C→F),IsOpen U ∧ ((0:ℝ),y)∈U ∧
    ContMDiffOn RC 𝓘(ℝ,F) ∞ b U ∧ ∀z∈U,0<z.1→b z=f (z.1,(0,z.2))):
 ∃w>0,∃g:ℝ×(ℝ×C)→F,ContMDiff RRC 𝓘(ℝ,F) ∞ g ∧
    (∀r∈Ioo (0:ℝ) w,∀v y,g (r,(v,y))=f (r,(v,y))) ∧ ∀r v y,g (r,(v+T,y))=g (r,(v,y)):=by
 obtain ⟨w,wp,g,gs,same⟩:=one_compact_angular_face_has_a_common_signed_radius_and_a_single_smooth_extension_of_all_its_actual_positive_zero_time_fields
   (fun z:ℝ×C=>f (z.1,(0,z.2))) loc
 let G:=fun z:ℝ×(ℝ×C)=>g (z.1,P (-z.2.1,z.2.2))
 have v:ContMDiff RRC 𝓘(ℝ,ℝ) ∞ (fun z:ℝ×(ℝ×C)=>z.2.1):=contMDiff_fst.comp contMDiff_snd
 have as_:ContMDiff RRC PC ∞ (fun z:ℝ×(ℝ×C)=>z.2.2):=contMDiff_snd.comp contMDiff_snd
 have ms:ContMDiff RRC 𝓘(ℝ,F) ∞ G:=gs.comp (contMDiff_fst.prodMk (sm.comp (v.neg.prodMk as_)))
 refine ⟨min w δ,lt_min wp dp,G,ms,?_,?_⟩
 · intro r hr v y
   change g (r,P (-v,y))=_
   exact (same r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ _).trans (read r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ v y)
 · intro r v y;change g (r,P (-(v+T),y))=g (r,P (-v,y));rw [period]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_compact_angular_face_has_a_common_signed_radius_and_a_single_smooth_extension_of_all_its_actual_positive_zero_time_fields
#print axioms EMClassification.C30RSeatEnds.the_actual_compact_stationary_angular_motion_extends_all_original_zero_time_potential_representatives_with_a_true_global_period_on_the_whole_signed_cylinder
