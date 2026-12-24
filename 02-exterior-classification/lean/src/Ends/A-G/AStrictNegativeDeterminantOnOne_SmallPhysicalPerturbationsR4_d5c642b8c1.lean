import C30RSeatEndsOneUniformLorentzDeterminantMarginAndTheMeasuredOriginalRowsControlBothPhysicalHodgeDualsAndAllOfTheLiteralCorrectedKillingTensorWithoutAnyLapseDenominatorR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod3.Recovery Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


theorem one_compact_true_angular_family_of_negative_determinant_matrices_has_a_single_positive_margin_both_for_the_entries_and_for_the_perturbed_physical_determinant {Q:Type*}[TopologicalSpace Q](K:Set Q)(kc:IsCompact K)
 (g:Q→Matrix Ix4 Ix4 ℝ)(gc:ContinuousOn g K)(negative:∀q∈K,(g q).det<0):
 ∃ν>0,∀q∈K,∀f:Matrix Ix4 Ix4 ℝ,(∀i j,|f i j-g q i j|≤ν)→f.det≤ -ν:=by
 let E₁:=Ix4→Ix4→ℝ
 let cube:Set E₁:=Icc (fun _ _=> (-1:ℝ)) (fun _ _=> (1:ℝ))
 let body:=g '' K
 have compactCube:IsCompact cube:=isCompact_Icc
 have hb:IsCompact body:=kc.image_of_continuousOn gc
 let t:ℝ×(E₁×Matrix Ix4 Ix4 ℝ)→Matrix Ix4 Ix4 ℝ:=fun p i j=>p.2.2 i j+p.1*p.2.1 i j
 have tc:Continuous t:=by
   apply continuous_pi;intro i;apply continuous_pi;intro j
   change Continuous (fun p:ℝ×(E₁×Matrix Ix4 Ix4 ℝ)=>p.2.2 i j+p.1*p.2.1 i j)
   have ev:Continuous (fun z:Ix4→Ix4→ℝ=>z i j):=(continuous_apply j : Continuous (fun v:Ix4→ℝ=>v j)).comp (continuous_apply i)
   have me:Continuous (fun z:Matrix Ix4 Ix4 ℝ=>z i j):=ev
   exact (me.comp (continuous_snd.comp continuous_snd)).add (continuous_fst.mul (ev.comp (continuous_fst.comp continuous_snd)))
 let O:Set (ℝ×(E₁×Matrix Ix4 Ix4 ℝ)):={p|(t p).det< -p.1}
 have oo:IsOpen O:=isOpen_lt (continuous_id.matrix_det.comp tc) continuous_fst.neg
 have good:({0}:Set ℝ)×ˢ(cube×ˢbody)⊆O:=by
   rintro ⟨s,h,m⟩ ⟨hs,_,⟨q,hq,rfl⟩⟩
   obtain rfl:s=0:=hs
   change (t (0,h,g q)).det< -(0:ℝ)
   have pure:t (0,h,g q)=g q:=by ext i j;simp [t]
   simpa only [pure,neg_zero] using negative q hq
 obtain ⟨U,V,ou,_,u0,whole,sub⟩:=generalized_tube_lemma isCompact_singleton (compactCube.prod hb) oo good
 obtain ⟨d,dp,ds⟩:=Metric.mem_nhds_iff.mp (ou.mem_nhds (u0 (mem_singleton (0:ℝ))))
 let ν:=d/2
 have vp:0<ν:=half_pos dp
 have vu:ν∈U:=by apply ds; simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos vp] using half_lt_self dp
 refine ⟨ν,vp,?_⟩
 intro q hq f close
 let h:E₁:=fun i j=>(f i j-g q i j)/ν
 have hc:h∈cube:=by
   constructor <;> intro i j
   · apply (le_div_iff₀ vp).2
     simpa using (abs_le.mp (close i j)).1
   · apply (div_le_iff₀ vp).2
     simpa using (abs_le.mp (close i j)).2
 have hit: (t (ν,h,g q)).det< -ν:=sub (show (ν,h,g q)∈U×ˢV from ⟨vu,whole ⟨hc,mem_image_of_mem g hq⟩⟩)
 have eq:t (ν,h,g q)=f:=by
   ext i j
   change g q i j+ν*((f i j-g q i j)/ν)=f i j
   field_simp [vp.ne'];ring
 rw [eq] at hit
 exact hit.le
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_compact_true_angular_family_of_negative_determinant_matrices_has_a_single_positive_margin_both_for_the_entries_and_for_the_perturbed_physical_determinant
