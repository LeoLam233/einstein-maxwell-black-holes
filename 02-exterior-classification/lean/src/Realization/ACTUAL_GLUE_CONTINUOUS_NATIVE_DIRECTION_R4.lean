import TOD2_REALIZATION_ACTUAL_GLUE_SAME_BUNDLED_FIELDS_SMOOTH_R5

/-! Contravariant one-fields descend in the real installed chart:
the genuine tangent maps, rather than unchanged coordinate rows,
identify the continuous native future directions. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
local notation "E" => SpaceTimeModel

variable {Y Z:Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace E Y] [ChartedSpace E Z]

theorem original_installed_continuous_direction_uses_exact_native_forward_rows
    [IsManifold STModel ∞ Y] [IsManifold STModel ∞ Z]
    (f:Y→Z) (hf:IsOpenEmbedding f) (y:Y) (z:Z)
    (read:chartAt E z=installedOpenChart f hf y)
    (J:Y→E≃L[ℝ]E) (DJ:∀p,(J p).toContinuousLinearMap=mfderiv STModel STModel f p)
    (fd:∀p,MDifferentiableAt STModel STModel f p)
    (v:(p:Y)→TVec p) (V:(p:Z)→TVec p)
    (agree:∀p,V (f p)=J p (v p))
    (Cv:ContinuousDirection v) :
    let b:=extChartAt STModel z
    ContinuousOn (fun x=>mfderiv STModel STModel b (b.symm x) (V (b.symm x))) b.target := by
  intro b
  let a:=extChartAt STModel y
  obtain ⟨T,Q⟩:=original_installed_self_chart_same_target_and_true_inverse f hf y z read
  change a.target=b.target at T
  change (b.symm:E→Z)=f∘a.symm at Q
  have Cv' := Cv y
  change ContinuousOn (fun x=>chartForward y (a.symm x) (v (a.symm x))) a.target at Cv'
  rw [T] at Cv'
  apply Cv'.congr
  intro x X
  let u:=a.symm x
  let p:=b.symm x
  let w:=chartForward y u (v u)
  have U : x∈a.target:=T.symm ▸ X
  have h : u∈a.source:=a.map_target U
  have D₀ : ContMDiffAt STModel STModel ∞ a.symm x :=
    (contMDiffOn_extChartAt_symm y).contMDiffAt ((isOpen_extChartAt_target y).mem_nhds U)
  have D : MDifferentiableAt STModel STModel a.symm x := D₀.mdifferentiableAt (by simp)
  have eq : (show E from mfderiv STModel STModel b.symm x w)=J u (v u) := by
    have H := congrArg (fun F:E→Z=>(show E from mfderiv STModel STModel F x w)) Q
    have K := mfderiv_comp_apply x (fd u) D w
    have Uv : (show E from mfderiv STModel STModel a.symm x w)=v u := by
      have B:=chartBackward_forward y u h (v u)
      change (show E from mfderiv STModel STModel a.symm (a u) w)=v u at B
      rw [show a u=x from a.right_inv U] at B
      exact B
    have R : (show E from mfderiv STModel STModel f u (v u))=J u (v u) :=
      (congrArg (fun L:E→L[ℝ]E=>L (v u)) (DJ u)).symm
    exact H.trans (K.trans ((congrArg (fun w:E=>mfderiv STModel STModel f u w) Uv).trans R))
  have Vnew : (V p:E)=J u (v u) :=
    (congrArg (fun q:Z=>(V q:E)) (congrFun Q x)).trans (agree u)
  have row := chartForward_backward z p (b.map_target X) w
  change (show E from mfderiv STModel STModel b p (mfderiv STModel STModel b.symm (b p) w))=w at row
  rw [show b p=x from b.right_inv X] at row
  have S := congrArg (fun d:E=>(show E from mfderiv STModel STModel b p d))
    (Vnew.trans eq.symm)
  exact S.trans row

variable {X I:Type*} {C:I→Type*}
  [TopologicalSpace X] [ChartedSpace E X] [∀i,TopologicalSpace (C i)] [∀i,ChartedSpace E (C i)]
  [IsManifold STModel ∞ X] [∀i,IsManifold STModel ∞ (C i)]

theorem original_actual_glued_direction_is_continuous_on_same_native_atlas
    (e:∀i,OpenPartialHomeomorph (C i) X)
    (smooth:let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
      IsManifold STModel ∞ (Space e)) :
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
    ∀(Jx:X→E≃L[ℝ]E) (Jc:∀i,C i→E≃L[ℝ]E)
      (Vx:(x:X)→TVec x) (Vc:∀i,(c:C i)→TVec c),
      (∀x,(Jx x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)→
      (∀i c,(Jc i c).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) c)→
      (∀i c,c∈(e i).source→∀u,Jc i c u=Jx (e i c) (mfderiv STModel STModel (e i) c u))→
      (∀i c,c∈(e i).source→mfderiv STModel STModel (e i) c (Vc i c)=Vx (e i c))→
      ContinuousDirection Vx→(∀i,ContinuousDirection (Vc i))→
      ContinuousDirection (originalGluedContravariantOne e Jx Jc Vx Vc) := by
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  let _ : IsManifold STModel ∞ (Space e):=smooth
  change ∀(Jx:X→E≃L[ℝ]E) (Jc:∀i,C i→E≃L[ℝ]E),_
  intro Jx Jc Vx Vc Dx Dc coc overlap Cx Cc
  obtain ⟨Xv,Cv⟩:=original_glued_contravariant_one_reads_exactly_both_physical_pieces
    e Jx Jc (fun i x=>mfderiv STModel STModel (e i) x) Vx Vc coc overlap
  rintro (x|⟨i,⟨x,h⟩⟩)
  · have df (y:X) : MDifferentiableAt STModel STModel (exteriorIncl e) y :=
      (original_installed_actual_smooth_inclusion_and_local_inverse («E» := E) (exteriorIncl e)
        (original_exterior_openEmbedding e) y (by exact Or.inl ⟨y,rfl⟩)).1.mdifferentiableAt (by simp)
    exact original_installed_continuous_direction_uses_exact_native_forward_rows (exteriorIncl e)
      (original_exterior_openEmbedding e) x (exteriorIncl e x) rfl Jx Dx df Vx _ Xv Cx
  · have df (y:C i) : MDifferentiableAt STModel STModel (collarIncl e i) y :=
      (original_installed_actual_smooth_inclusion_and_local_inverse («E» := E) (collarIncl e i)
        (original_collar_openEmbedding e i) y (by exact Or.inr ⟨⟨i,y⟩,rfl⟩)).1.mdifferentiableAt (by simp)
    exact original_installed_continuous_direction_uses_exact_native_forward_rows (collarIncl e i)
      (original_collar_openEmbedding e i) x (Sum.inr ⟨i,⟨x,h⟩⟩) rfl (Jc i) (Dc i) df (Vc i) _ (Cv i) (Cc i)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_installed_continuous_direction_uses_exact_native_forward_rows
#print axioms EMClassification.ConverseGlue.original_actual_glued_direction_is_continuous_on_same_native_atlas
