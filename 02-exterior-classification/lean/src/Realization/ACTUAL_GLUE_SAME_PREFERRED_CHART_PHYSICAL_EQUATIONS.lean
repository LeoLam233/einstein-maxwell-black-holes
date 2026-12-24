import TOD2_REALIZATION_ACTUAL_GLUE_SAME_BUNDLED_FIELDS_SMOOTH_R5
import TOD2_REALIZATION_ACTUAL_ELECTROVAC_OPEN_GERM_REWRITE

/-! The native and installed preferred charts read the same
two tensor fields on their *entire open target*. This transports
the actual nonlinear physical equations, not merely point values. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel
variable {Y Z:Type*} [TopologicalSpace Y] [TopologicalSpace Z] [ChartedSpace E Y] [ChartedSpace E Z]
  [IsManifold STModel ∞ Y] [IsManifold STModel ∞ Z]

theorem original_glued_installed_chart_satisfies_same_native_physical_equations
    (f:Y→Z) (hf:IsOpenEmbedding f) (p:Y) (q:Z)
    (r:chartAt E q=installedOpenChart f hf p)
    (J:Y→E≃L[ℝ]E) (DJ:∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel f x)
    (d:∀x,MDifferentiableAt STModel STModel f x)
    (g F:MetricField Y) (G B:MetricField Z)
    (gR:∀p u v,G (f p) (J p u) (J p v)=g p u v)
    (fR:∀p u v,B (f p) (J p u) (J p v)=F p u v)
    (Eq:PhysicalEquations g F) (z:E) (Z:z∈(extChartAt STModel q).target) :
    EinsteinMaxwellAt (coordTensor G q) (coordTensor B q) z := by
  let A:=extChartAt STModel p
  let W:=extChartAt STModel q
  have Td : W.target=A.target:=
    (original_installed_two_tensor_reads_exact_chart_from_true_inclusion f hf p q r J DJ d g G gR 0 0).1
  have EG : EqOn (coordTensor G q) (coordTensor g p) W.target := by
    intro x X
    ext i j
    exact (original_installed_two_tensor_reads_exact_chart_from_true_inclusion
      f hf p q r J DJ d g G gR (eAxis i) (eAxis j)).2 x X
  have EB : EqOn (coordTensor B q) (coordTensor F p) W.target := by
    intro x X
    ext i j
    exact (original_installed_two_tensor_reads_exact_chart_from_true_inclusion
      f hf p q r J DJ d F B fR (eAxis i) (eAxis j)).2 x X
  exact (converse_actual_electrovac_rewrites_same_open_overlap _ _ _ _ W.target
    (isOpen_extChartAt_target q) EG EB z Z).2 (Eq p z (Td ▸ Z))

variable {X I K:Type*} {C:I→Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace X] [ChartedSpace K X] [∀i,TopologicalSpace (C i)] [∀i,ChartedSpace K (C i)]

theorem original_glued_two_physical_fields_solve_from_same_native_equations
    (L:K≃L[ℝ]E) (e:∀i,OpenPartialHomeomorph (C i) X)
    [IsManifold (modelWithCornersSelf ℝ K) ∞ X] [∀i,IsManifold (modelWithCornersSelf ℝ K) ∞ (C i)]
    (smooth:let _ : ChartedSpace K (Space e):=originalGluedChartedSpace e
      IsManifold (modelWithCornersSelf ℝ K) ∞ (Space e)) :
    let _ : ChartedSpace K (Space e):=originalGluedChartedSpace e
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace L
    let _ : ∀i,ChartedSpace E (C i):=fun _=>actualLinearReceivingChartedSpace L
    let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace L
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
  let _ : ChartedSpace K (Space e):=originalGluedChartedSpace e
  let _ : IsManifold (modelWithCornersSelf ℝ K) ∞ (Space e):=smooth
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace L
  let _ : ∀i,ChartedSpace E (C i):=fun _=>actualLinearReceivingChartedSpace L
  let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace L
  let _ : IsManifold STModel ∞ X:=actual_linear_receiving_atlas_has_same_smooth_transition L
  let _ : ∀i,IsManifold STModel ∞ (C i):=fun _=>actual_linear_receiving_atlas_has_same_smooth_transition L
  let _ : IsManifold STModel ∞ (Space e):=actual_linear_receiving_atlas_has_same_smooth_transition L
  dsimp only
  intro g F gC FC G B Jx Jc DJx DJc GX FX GC CF EQ ECP q y Y
  rcases q with p|⟨i,⟨p,h⟩⟩
  · let f:=exteriorIncl e
    let hf:=original_exterior_openEmbedding e
    have FD (x:X) : MDifferentiableAt STModel STModel f x :=
      (original_installed_published_embedding_tangent_equiv L f hf x (Or.inl ⟨x,rfl⟩)).1.mdifferentiableAt (by simp)
    have R : chartAt E (f p)=installedOpenChart f hf p := by
      change (exteriorInstalledChart e p).trans L.toHomeomorph.toOpenPartialHomeomorph=_
      exact OpenPartialHomeomorph.trans_assoc _ _ _
    exact original_glued_installed_chart_satisfies_same_native_physical_equations f hf p
      (f p) R Jx DJx FD g F G B GX FX EQ y Y
  · let f:=collarIncl e i
    let hf:=original_collar_openEmbedding e i
    have FD (x:C i) : MDifferentiableAt STModel STModel f x :=
      (original_installed_published_embedding_tangent_equiv L f hf x (Or.inr ⟨⟨i,x⟩,rfl⟩)).1.mdifferentiableAt (by simp)
    let z:Space e:=Sum.inr ⟨i,⟨p,h⟩⟩
    have R : chartAt E z=installedOpenChart f hf p := by
      change (collarInstalledChart e i p).trans L.toHomeomorph.toOpenPartialHomeomorph=_
      exact OpenPartialHomeomorph.trans_assoc _ _ _
    exact original_glued_installed_chart_satisfies_same_native_physical_equations f hf p
      z R (Jc i) (DJc i) FD (gC i) (FC i) G B (GC i) (CF i) (ECP i) y Y

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_glued_installed_chart_satisfies_same_native_physical_equations
#print axioms EMClassification.ConverseGlue.original_glued_two_physical_fields_solve_from_same_native_equations
