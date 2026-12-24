import TOD2_REALIZATION_ACTUAL_GLUE_NATIVE_TANGENT_COCYCLE_R3

/-! Smoothness of the descended native tensor in the installed
physical atlas: its actual written pullback on each entire preferred
chart is the original native field, including across the overlap. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

variable {Y Z:Type*} [TopologicalSpace Y] [TopologicalSpace Z] [ChartedSpace E Y] [ChartedSpace E Z]

theorem original_installed_self_chart_same_target_and_true_inverse
    (f:Y→Z) (hf:IsOpenEmbedding f) (y:Y) (z:Z)
    (read:chartAt E z=installedOpenChart f hf y) :
    let a:=extChartAt STModel y
    let b:=extChartAt STModel z
    a.target=b.target ∧ b.symm=f∘a.symm := by
  intro a b
  let c:=chartAt E y
  let _ : Nonempty Y:=⟨y⟩
  let P:=hf.toOpenPartialHomeomorph f
  have he : chartAt E z=P.symm.trans c := read
  have inv' : (chartAt E z).symm=f∘c.symm := by
    rw [he]
    funext u
    change P (c.symm u)=f (c.symm u)
    exact congrFun (hf.toOpenPartialHomeomorph_apply f) _
  have ht : c.target=(chartAt E z).target := by
    rw [he]
    ext u
    constructor
    · intro hu
      obtain ⟨W,R⟩:=installedOpenChart_at_embed f hf y (c.symm u) (c.map_target hu)
      have U := (installedOpenChart f hf y).map_source W
      rwa [R,c.right_inv hu] at U
    · intro hu
      obtain ⟨x,hx,_,R⟩:=installed_open_chart_source_has_same_local_origin ( «E» := SpaceTimeModel )
        f hf y ((P.symm.trans c).symm u) ((P.symm.trans c).map_target hu)
      change (P.symm.trans c) ((P.symm.trans c).symm u)=c x at R
      rw [(P.symm.trans c).right_inv hu] at R
      exact R ▸ c.map_source hx
  refine ⟨?_,inv'⟩
  simpa only [a,b,extChartAt_target,modelWithCornersSelf_coe_symm,modelWithCornersSelf_coe,
    range_id,preimage_id,inter_univ] using ht

theorem original_installed_two_tensor_reads_exact_chart_from_true_inclusion
    [IsManifold STModel ∞ Y] [IsManifold STModel ∞ Z]
    (f:Y→Z) (hf:IsOpenEmbedding f) (y:Y) (z:Z)
    (read:chartAt E z=installedOpenChart f hf y)
    (J:Y→E≃L[ℝ]E) (DJ:∀p,(J p).toContinuousLinearMap=mfderiv STModel STModel f p)
    (fd:∀p,MDifferentiableAt STModel STModel f p)
    (B:MetricField Y) (G:MetricField Z) (BG:∀p u v,G (f p) (J p u) (J p v)=B p u v)
    (u v:E) :
    let b:=extChartAt STModel z
    let a:=extChartAt STModel y
    b.target=a.target∧
    ∀x∈b.target,G (b.symm x) (mfderiv STModel STModel b.symm x u)
          (mfderiv STModel STModel b.symm x v)=
        B (a.symm x) (mfderiv STModel STModel a.symm x u)
          (mfderiv STModel STModel a.symm x v) := by
  intro b a
  obtain ⟨E₀,E₁⟩:=original_installed_self_chart_same_target_and_true_inverse f hf y z read
  refine ⟨E₀.symm,?_⟩
  intro x hx
  have X : x∈a.target:=E₀.symm ▸ hx
  change a.target=b.target at E₀
  change (b.symm:E→Z)=f∘a.symm at E₁
  have A₀ : ContMDiffAt STModel STModel ∞ a.symm x :=
    (contMDiffOn_extChartAt_symm y).contMDiffAt ((isOpen_extChartAt_target y).mem_nhds X)
  have A : MDifferentiableAt STModel STModel a.symm x := A₀.mdifferentiableAt (by simp)
  have De : (show E→L[ℝ]E from mfderiv STModel STModel b.symm x)=
      (show E→L[ℝ]E from mfderiv STModel STModel (f∘a.symm) x) :=
    congrArg (fun f₀:E→Z=>(show E→L[ℝ]E from mfderiv STModel STModel f₀ x)) E₁
  have D (w:E) : mfderiv STModel STModel b.symm x w=
      J (a.symm x) (mfderiv STModel STModel a.symm x w) := by
    have M : (show E from mfderiv STModel STModel (f∘a.symm) x w)=
        (show E from mfderiv STModel STModel f (a.symm x) (mfderiv STModel STModel a.symm x w)) :=
      mfderiv_comp_apply x (fd (a.symm x)) A w
    have N : (show E from mfderiv STModel STModel f (a.symm x) (mfderiv STModel STModel a.symm x w))=
        J (a.symm x) (mfderiv STModel STModel a.symm x w) :=
      (congrArg (fun K:E→L[ℝ]E=>K (mfderiv STModel STModel a.symm x w)) (DJ _)).symm
    exact (congrArg (fun L:E→L[ℝ]E=>L w) De).trans (M.trans N)
  exact (congrArg (fun p:Z=>G p (mfderiv STModel STModel b.symm x u) (mfderiv STModel STModel b.symm x v))
      (congrFun E₁ x)).trans (by rw [D u,D v];exact BG _ _ _)

variable {X I K:Type*} {C:I→Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace X] [ChartedSpace K X] [∀i,TopologicalSpace (C i)] [∀i,ChartedSpace K (C i)]

theorem original_glued_bundled_same_tensor_is_smooth_in_actual_preferred_charts
    (L:K≃L[ℝ]E) (e:∀i,OpenPartialHomeomorph (C i) X)
    [IsManifold (modelWithCornersSelf ℝ K) ∞ X] [∀i,IsManifold (modelWithCornersSelf ℝ K) ∞ (C i)]
    (smooth:let _ : ChartedSpace K (Space e):=originalGluedChartedSpace e
      IsManifold (modelWithCornersSelf ℝ K) ∞ (Space e)) :
    let _ : ChartedSpace K (Space e):=originalGluedChartedSpace e
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace L
    let _ : ∀i,ChartedSpace E (C i):=fun _=>actualLinearReceivingChartedSpace L
    let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace L
    ∀ (B:MetricField X) (Q:∀i,MetricField (C i)),
      SmoothTwoTensor B→(∀i,SmoothTwoTensor (Q i))→
      ∀ (Jx:X→E≃L[ℝ]E) (Jc:∀i,C i→E≃L[ℝ]E),
      (∀x,(Jx x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)→
      (∀i c,(Jc i c).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) c)→
      (∀i c,c∈(e i).source→∀u,Jc i c u=Jx (e i c) (mfderiv STModel STModel (e i) c u))→
      (∀i c,c∈(e i).source→∀u v,B (e i c) (mfderiv STModel STModel (e i) c u)
        (mfderiv STModel STModel (e i) c v)=Q i c u v)→
      SmoothTwoTensor (originalGluedMetricField e Jx Jc B Q) := by
  let _ : ChartedSpace K (Space e):=originalGluedChartedSpace e
  let _ : IsManifold (modelWithCornersSelf ℝ K) ∞ (Space e):=smooth
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace L
  let _ : ∀i,ChartedSpace E (C i):=fun _=>actualLinearReceivingChartedSpace L
  let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace L
  let _ : IsManifold STModel ∞ X:=actual_linear_receiving_atlas_has_same_smooth_transition L
  let _ : ∀i,IsManifold STModel ∞ (C i):=fun _=>actual_linear_receiving_atlas_has_same_smooth_transition L
  let _ : IsManifold STModel ∞ (Space e):=actual_linear_receiving_atlas_has_same_smooth_transition L
  dsimp only
  intro B Q BX QC Jx Jc DJx DJc coc iso
  let G:=originalGluedMetricField e Jx Jc B Q
  have ⟨XG,CG⟩:=original_glued_bundled_metricField_exact_physical_component e Jx Jc
    (fun i c=>mfderiv STModel STModel (e i) c) B Q coc iso
  intro p b u v
  rcases p with p|⟨i,⟨p,h⟩⟩
  · let f:=exteriorIncl e
    let hf:=original_exterior_openEmbedding e
    have FD (y:X) : MDifferentiableAt STModel STModel f y :=
      (original_installed_published_embedding_tangent_equiv L f hf y (Or.inl ⟨y,rfl⟩)).1.mdifferentiableAt (by simp)
    have R : chartAt E (f p)=installedOpenChart f hf p := by
      change (exteriorInstalledChart e p).trans L.toHomeomorph.toOpenPartialHomeomorph=_
      exact OpenPartialHomeomorph.trans_assoc _ _ _
    obtain ⟨E₀,H⟩:=original_installed_two_tensor_reads_exact_chart_from_true_inclusion f hf p
      (f p) R Jx DJx FD B G XG u v
    have W:=BX p u v
    rw [←E₀] at W
    exact W.congr H
  · let f:=collarIncl e i
    let hf:=original_collar_openEmbedding e i
    have FD (y:C i) : MDifferentiableAt STModel STModel f y :=
      (original_installed_published_embedding_tangent_equiv L f hf y (Or.inr ⟨⟨i,y⟩,rfl⟩)).1.mdifferentiableAt (by simp)
    let z:Space e:=Sum.inr ⟨i,⟨p,h⟩⟩
    have R : chartAt E z=installedOpenChart f hf p := by
      change (collarInstalledChart e i p).trans L.toHomeomorph.toOpenPartialHomeomorph=_
      exact OpenPartialHomeomorph.trans_assoc _ _ _
    obtain ⟨E₀,H⟩:=original_installed_two_tensor_reads_exact_chart_from_true_inclusion f hf p
      z R (Jc i) (DJc i) FD (Q i) G (CG i) u v
    have W:=QC i p u v
    rw [←E₀] at W
    exact W.congr H

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_installed_self_chart_same_target_and_true_inverse
#print axioms EMClassification.ConverseGlue.original_installed_two_tensor_reads_exact_chart_from_true_inclusion
#print axioms EMClassification.ConverseGlue.original_glued_bundled_same_tensor_is_smooth_in_actual_preferred_charts
