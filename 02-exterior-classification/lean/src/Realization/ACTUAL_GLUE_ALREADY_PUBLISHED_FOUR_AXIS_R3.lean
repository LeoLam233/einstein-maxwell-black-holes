import TOD2_REALIZATION_ACTUAL_GLUE_NATIVE_TANGENT_COCYCLE_R3
import TOD2_REALIZATION_ACTUAL_GLUE_SAME_PREFERRED_CHART_PHYSICAL_EQUATIONS

/-! The exact original native embeddings also work when all charts
are already in the published coordinates. No transported atlas is
inserted to make the old Cartesian MP chart agree by type conversion. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
local notation "E" => SpaceTimeModel

variable {X I:Type*} {C:I→Type*}
  [TopologicalSpace X] [ChartedSpace E X] [∀i,TopologicalSpace (C i)] [∀i,ChartedSpace E (C i)]

theorem original_actual_already_published_glued_tangent_cocycle
    [IsManifold (modelWithCornersSelf ℝ E) ∞ X] [∀i,IsManifold (modelWithCornersSelf ℝ E) ∞ (C i)]
    (e:∀i,OpenPartialHomeomorph (C i) X)
    (smooth:let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
      IsManifold (modelWithCornersSelf ℝ E) ∞ (Space e)) :
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e



    (∀i,ContMDiffOn STModel STModel ∞ (e i) (e i).source) →
    ∃ (Jx:X→SpaceTimeModel≃L[ℝ]SpaceTimeModel)
      (Jc:∀i,C i→SpaceTimeModel≃L[ℝ]SpaceTimeModel),
      (∀x,(Jx x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x) ∧
      (∀i c,(Jc i c).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) c) ∧
      ∀i c,c∈(e i).source→∀u:SpaceTimeModel,
        Jc i c u=Jx (e i c) (mfderiv STModel STModel (e i) c u) := by
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  let _ : IsManifold (modelWithCornersSelf ℝ E) ∞ (Space e):=smooth



  change (∀i,ContMDiffOn STModel STModel ∞ (e i) (e i).source) → _
  intro T
  have Ex (x:X) := original_installed_actual_embedding_tangent_equivalence («E» := E) (exteriorIncl e)
    (original_exterior_openEmbedding e) x (by exact Or.inl ⟨x,rfl⟩)
  have C₀ (i:I) (c:C i) := original_installed_actual_embedding_tangent_equivalence («E» := E) (collarIncl e i)
    (original_collar_openEmbedding e i) c (by exact Or.inr ⟨⟨i,c⟩,rfl⟩)
  choose Jx JxEq _JxInv using Ex
  choose Jc JcEq _JcInv using C₀
  refine ⟨Jx,Jc,JxEq,JcEq,?_⟩
  intro i c hc u
  have D : MDifferentiableAt STModel STModel (e i) c :=
    ((T i).contMDiffAt ((e i).open_source.mem_nhds hc)).mdifferentiableAt (by simp)
  have D₁ : MDifferentiableAt STModel STModel (exteriorIncl e) (e i c) :=
    (original_installed_actual_smooth_inclusion_and_local_inverse («E» := E) (exteriorIncl e)
      (original_exterior_openEmbedding e) (e i c) (by exact Or.inl ⟨e i c,rfl⟩)).1.mdifferentiableAt (by simp)
  have G : collarIncl e i=ᶠ[𝓝 c](exteriorIncl e∘e i) :=
    ((e i).open_source.eventually_mem hc).mono (fun x hx=>collarIncl_agrees e i x hx)
  have H : mfderiv STModel STModel (collarIncl e i) c=
      (tangentSpaceCast STModel ((exteriorIncl e∘e i) c) (collarIncl e i c)).toContinuousLinearMap ∘L
        mfderiv STModel STModel (exteriorIncl e∘e i) c := G.mfderiv_eq
  have HC : mfderiv STModel STModel (collarIncl e i) c u =
      mfderiv STModel STModel (exteriorIncl e∘e i) c u :=
    congrArg (fun A:SpaceTimeModel→L[ℝ]SpaceTimeModel=>A u) H
  change (Jc i c).toContinuousLinearMap u=
    (Jx (e i c)).toContinuousLinearMap (mfderiv STModel STModel (e i) c u)
  calc
    _ = (show SpaceTimeModel from mfderiv STModel STModel (collarIncl e i) c u) :=
      congrArg (fun A:SpaceTimeModel→L[ℝ]SpaceTimeModel=>A u) (JcEq i c)
    _ = (show SpaceTimeModel from mfderiv STModel STModel (exteriorIncl e∘e i) c u) := HC
    _ = (show SpaceTimeModel from mfderiv STModel STModel (exteriorIncl e) (e i c)
        (mfderiv STModel STModel (e i) c u)) := mfderiv_comp_apply c D₁ D u
    _ = _ := (congrArg (fun A:SpaceTimeModel→L[ℝ]SpaceTimeModel=>
        A (mfderiv STModel STModel (e i) c u)) (JxEq (e i c))).symm

theorem original_glued_already_published_bundled_tensor_is_smooth
    (e:∀i,OpenPartialHomeomorph (C i) X)
    [IsManifold (modelWithCornersSelf ℝ E) ∞ X] [∀i,IsManifold (modelWithCornersSelf ℝ E) ∞ (C i)]
    (smooth:let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
      IsManifold (modelWithCornersSelf ℝ E) ∞ (Space e)) :
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e



    ∀ (B:MetricField X) (Q:∀i,MetricField (C i)),
      SmoothTwoTensor B→(∀i,SmoothTwoTensor (Q i))→
      ∀ (Jx:X→E≃L[ℝ]E) (Jc:∀i,C i→E≃L[ℝ]E),
      (∀x,(Jx x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)→
      (∀i c,(Jc i c).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) c)→
      (∀i c,c∈(e i).source→∀u,Jc i c u=Jx (e i c) (mfderiv STModel STModel (e i) c u))→
      (∀i c,c∈(e i).source→∀u v,B (e i c) (mfderiv STModel STModel (e i) c u)
        (mfderiv STModel STModel (e i) c v)=Q i c u v)→
      SmoothTwoTensor (originalGluedMetricField e Jx Jc B Q) := by
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  let _ : IsManifold (modelWithCornersSelf ℝ E) ∞ (Space e):=smooth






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
      (original_installed_actual_smooth_inclusion_and_local_inverse («E» := E) f hf y (by exact Or.inl ⟨y,rfl⟩)).1.mdifferentiableAt (by simp)
    have R : chartAt E (f p)=installedOpenChart f hf p := rfl
    obtain ⟨E₀,H⟩:=original_installed_two_tensor_reads_exact_chart_from_true_inclusion f hf p
      (f p) R Jx DJx FD B G XG u v
    have W:=BX p u v
    rw [←E₀] at W
    exact W.congr H
  · let f:=collarIncl e i
    let hf:=original_collar_openEmbedding e i
    have FD (y:C i) : MDifferentiableAt STModel STModel f y :=
      (original_installed_actual_smooth_inclusion_and_local_inverse («E» := E) f hf y (by exact Or.inr ⟨⟨i,y⟩,rfl⟩)).1.mdifferentiableAt (by simp)
    let z:Space e:=Sum.inr ⟨i,⟨p,h⟩⟩
    have R : chartAt E z=installedOpenChart f hf p := rfl
    obtain ⟨E₀,H⟩:=original_installed_two_tensor_reads_exact_chart_from_true_inclusion f hf p
      z R (Jc i) (DJc i) FD (Q i) G (CG i) u v
    have W:=QC i p u v
    rw [←E₀] at W
    exact W.congr H

theorem original_glued_already_published_fields_satisfy_same_native_equations
    (e:∀i,OpenPartialHomeomorph (C i) X)
    [IsManifold (modelWithCornersSelf ℝ E) ∞ X] [∀i,IsManifold (modelWithCornersSelf ℝ E) ∞ (C i)]
    (smooth:let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
      IsManifold (modelWithCornersSelf ℝ E) ∞ (Space e)) :
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e



    ∀(g F:MetricField X) (gC FC:∀i,MetricField (C i)) (G B:MetricField (Space e))
      (Jx:X→E≃L[ℝ]E) (Jc:∀i,C i→E≃L[ℝ]E),
      (∀x,(Jx x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x) →
      (∀i c,(Jc i c).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) c) →
      (∀p u v,G (exteriorIncl e p) (Jx p u) (Jx p v)=g p u v) →
      (∀p u v,B (exteriorIncl e p) (Jx p u) (Jx p v)=F p u v) →
      (∀i p u v,G (collarIncl e i p) (Jc i p u) (Jc i p v)=gC i p u v) →
      (∀i p u v,B (collarIncl e i p) (Jc i p u) (Jc i p v)=FC i p u v) →
      PhysicalEquations g F → (∀i,PhysicalEquations (gC i) (FC i)) →
      PhysicalEquations G B := by
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  let _ : IsManifold (modelWithCornersSelf ℝ E) ∞ (Space e):=smooth






  dsimp only
  intro g F gC FC G B Jx Jc DJx DJc GX FX GC CF EQ ECP q y Y
  rcases q with p|⟨i,⟨p,h⟩⟩
  · let f:=exteriorIncl e
    let hf:=original_exterior_openEmbedding e
    have FD (x:X) : MDifferentiableAt STModel STModel f x :=
      (original_installed_actual_smooth_inclusion_and_local_inverse («E» := E) f hf x (by exact Or.inl ⟨x,rfl⟩)).1.mdifferentiableAt (by simp)
    have R : chartAt E (f p)=installedOpenChart f hf p := rfl
    exact original_glued_installed_chart_satisfies_same_native_physical_equations f hf p
      (f p) R Jx DJx FD g F G B GX FX EQ y Y
  · let f:=collarIncl e i
    let hf:=original_collar_openEmbedding e i
    have FD (x:C i) : MDifferentiableAt STModel STModel f x :=
      (original_installed_actual_smooth_inclusion_and_local_inverse («E» := E) f hf x (by exact Or.inr ⟨⟨i,x⟩,rfl⟩)).1.mdifferentiableAt (by simp)
    let z:Space e:=Sum.inr ⟨i,⟨p,h⟩⟩
    have R : chartAt E z=installedOpenChart f hf p := rfl
    exact original_glued_installed_chart_satisfies_same_native_physical_equations f hf p
      z R (Jc i) (DJc i) FD (gC i) (FC i) G B (GC i) (CF i) (ECP i) y Y

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_already_published_glued_tangent_cocycle
#print axioms EMClassification.ConverseGlue.original_glued_already_published_bundled_tensor_is_smooth
#print axioms EMClassification.ConverseGlue.original_glued_already_published_fields_satisfy_same_native_equations
