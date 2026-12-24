import C30RSeatEndsTheMeasuredObserverForAWhollyAttainedOriginalComponentKeepsTheActualPositiveAngularImmersionAndItsNativeAmbientInverseInTheSameAxisGaugeR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

theorem the_positive_original_screen_metric_of_a_physical_point_map_stays_positive_on_all_nonzero_angular_vectors_of_each_unchanged_open_material_body
 {X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X]
 (H:ClassificationInput (M:=M) (S:=S))(q:X→M)(O:TopologicalSpace.Opens X)
 (qs:ContMDiff 𝓘(ℝ,ℝ×ℝ) STModel ∞ q)
 (pos:∀x∈O,∀u:ℝ×ℝ,u≠0→H.g (q x) (mfderiv 𝓘(ℝ,ℝ×ℝ) STModel q x u) (mfderiv 𝓘(ℝ,ℝ×ℝ) STModel q x u)>0):
 let q':=fun x:↥O=>q x.val
 ∀x:↥O,∀v:ℝ×ℝ,v≠0→0<H.g (q' x) (mfderiv 𝓘(ℝ,ℝ×ℝ) STModel q' x v) (mfderiv 𝓘(ℝ,ℝ×ℝ) STModel q' x v):=by
 classical
 intro q' x v nv
 let I:=𝓘(ℝ,ℝ×ℝ)
 let back:X→↥O:=fun y=>if hy:y∈O then ⟨y,hy⟩ else x
 let inc:↥O→X:=Subtype.val
 have left:back∘inc=id:=by funext y;change (if hy:y.val∈O then (⟨y.val,hy⟩:↥O) else x)=y;rw [dif_pos y.prop]
 have db:ContMDiffAt I I ∞ back x.val:=by
   apply (contMDiffAt_subtype_iff (I:=I) (I':=I) (U:=O) (f:=back) (x:=x)).mp
   change ContMDiffAt I I ∞ (back∘inc) x
   rw [left];exact contMDiffAt_id
 have di:MDifferentiableAt I I inc x:=(contMDiff_subtype_val (I:=I) (n:=∞) (U:=O) x).mdifferentiableAt (by simp)
 let V:ℝ×ℝ:=mfderiv I I inc x v
 have vi:V≠0:=by
   intro hv
   have h:=mfderiv_comp_apply x (db.mdifferentiableAt (by simp)) di v
   change mfderiv I I (back∘inc) x v=mfderiv I I back x.val V at h
   rw [left,mfderiv_id,hv,map_zero] at h
   exact nv h
 have same:=mfderiv_comp_apply x ((qs (inc x)).mdifferentiableAt (by simp)) di v
 change (show SpaceTimeModel from mfderiv I STModel q' x v)=(show SpaceTimeModel from mfderiv I STModel q x.val V) at same
 let G:ChartBilinear:=H.g (q' x)
 change 0<G (mfderiv I STModel q' x v) (mfderiv I STModel q' x v)
 have eqG:=congrArg (fun z:SpaceTimeModel=>G z z) same
 exact (show 0<G (mfderiv I STModel q x.val V) (mfderiv I STModel q x.val V) from pos x.val x.property V vi).trans_eq eqG.symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_positive_original_screen_metric_of_a_physical_point_map_stays_positive_on_all_nonzero_angular_vectors_of_each_unchanged_open_material_body
