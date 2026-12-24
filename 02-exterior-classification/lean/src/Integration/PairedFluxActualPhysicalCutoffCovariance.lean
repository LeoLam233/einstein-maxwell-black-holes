import integration_tod3.PairedFluxActualPartitionToStokes

/-! The cutoff product appearing in the true finite Stokes equality
has the same value in every original physical chart. Its covector
is the derivative of the same actual cutoff, paired with the
same switched vector; neither a free jet nor a collar-specific
weighted divergence is used. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
variable {M : Type*} [TopologicalSpace M]

theorem ActualWrittenSwitchedField.actual_vector_read_coherent
    {A : ActualSpatialMetricAtlas M} (W : ActualWrittenSwitchedField A)
    (p q x : M) (hx : x∈(A.chart p).source∩(A.chart q).source) :
    actualNativeSwitchVector (W.left p) (W.right p) (W.E p) (W.J p) (A.chart p x)=
      actualNativeSpatialVectorPull (A.transition p q)
        (actualNativeSwitchVector (W.left q) (W.right q) (W.E q) (W.J q)) (A.chart p x) := by
  unfold actualNativeSwitchVector actualNativeSpatialVectorPull
  rw [A.transition_reads hx.1,Matrix.mulVec_add,Matrix.mulVec_smul,
    W.leftRead p q x hx,W.rightRead p q x hx,W.ERead p q x hx,W.JRead p q x hx]
  unfold actualNativeSpatialVectorPull
  rw [A.transition_reads hx.1]

def ActualWrittenSwitchedField.weightInChart {A : ActualSpatialMetricAtlas M}
    (W : ActualWrittenSwitchedField A) (χ : M→ℝ) (p : M) (z : SpaceModel) : ℝ :=
  let c := χ ∘ (A.chart p).symm
  c z*actualNativeSwitchIntrinsicDensity (A.metric p) (W.left p) (W.right p) (W.E p) (W.J p) z+
    dot (fun i=>normCutSpatialPartial c z i)
      (actualNativeSwitchVector (W.left p) (W.right p) (W.E p) (W.J p) z)

theorem ActualWrittenSwitchedField.actual_cutoff_weight_coherent
    {A : ActualSpatialMetricAtlas M} (W : ActualWrittenSwitchedField A)
    (χ : M→ℝ) (p q x : M) (hx : x∈(A.chart p).source∩(A.chart q).source)
    (dχ : DifferentiableAt ℝ (χ ∘ (A.chart q).symm) (A.chart q x)) :
    W.weightInChart χ p (A.chart p x)=W.weightInChart χ q (A.chart q x) := by
  let e := A.chart p
  let E := A.chart q
  let F := A.transition p q
  let v := e x
  let z := F v
  let cp := χ ∘ e.symm
  let cq := χ ∘ E.symm
  let J := actualSpatialJacobian F v
  let V := actualNativeSwitchVector (W.left q) (W.right q) (W.E q) (W.J q)
  have read : z=E x := A.transition_reads hx.1
  have shared := actual_spatialAtlas_local_written_overlap A p q x hx
  have P : (cq ∘ F)=ᶠ[𝓝 v] cp := shared.mono (fun y hy=>by
    change χ (E.symm (E (e.symm y)))=χ (e.symm y)
    rw [E.left_inv hy.2.2])
  have FD := A.transitionDiff p q x hx
  have dc : DifferentiableAt ℝ cq z := read.symm ▸ dχ
  have metric : A.metric p v=actualNativeSpatialMetricPull (A.metric q) F v :=
    A.metricTransition p q x hx
  have qv : 0<(A.metric q z).det := by rw [read]; exact A.metricPositive q _ (E.map_source hx.2)
  have nV : 0<actualHorizontalChartDensity (A.metric p) v :=
    Real.sqrt_pos_of_pos (A.metricPositive p _ (e.map_source hx.1))
  have pos := actual_native_spatial_same_volume_density (A.metric q) F v qv.le
  unfold actualHorizontalChartDensity at pos nV
  rw [←metric] at pos
  have inv : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hd : (fderiv ℝ F v).det=0 := (actual_spatial_transfer_det (fderiv ℝ F v)).symm.trans h
    rw [hd,abs_zero,zero_mul] at pos
    exact nV.ne' pos
  have same (i : Ix3) : normCutSpatialPartial cp v i=normCutSpatialPartial (cq ∘ F) v i :=
    congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) P.symm.fderiv_eq
  have D := actual_spatial_cotangent_chain_vector_pair cq F V v FD dc inv
  unfold ActualWrittenSwitchedField.weightInChart
  change cp v * _ + _=cq (E x)* _+_
  have cc : cp v=cq (E x) := by
    change χ (e.symm (e x))=χ (E.symm (E x))
    rw [e.left_inv hx.1,E.left_inv hx.2]
  rw [cc,W.actual_same_intrinsic_scalar p q x hx,W.actual_vector_read_coherent p q x hx]
  change cq (E x)*_+dot (fun i=>normCutSpatialPartial cp v i) (actualNativeSpatialVectorPull F V v)=_
  rw [show (fun i : Ix3=>normCutSpatialPartial cp v i)=(fun i=>normCutSpatialPartial (cq ∘ F) v i) from funext same]
  rw [←read]
  exact congrArg (fun u : ℝ=>cq z * actualNativeSwitchIntrinsicDensity
    (A.metric q) (W.left q) (W.right q) (W.E q) (W.J q) z+u) D

theorem ActualWrittenSwitchedField.actual_physical_cutoff_read_any_chart
    {A : ActualSpatialMetricAtlas M} (W : ActualWrittenSwitchedField A)
    (χ : M→ℝ) (p x : M) (hx : x∈(A.chart p).source)
    (dχ : DifferentiableAt ℝ (χ ∘ (A.chart p).symm) (A.chart p x)) :
    W.physicalWeightedAt χ x=W.weightInChart χ p (A.chart p x) := by
  have H := W.actual_cutoff_weight_coherent χ x p x ⟨A.memSource x,hx⟩ dχ
  unfold ActualWrittenSwitchedField.weightInChart at H
  simp only [Function.comp_apply,(A.chart x).left_inv (A.memSource x)] at H
  exact H

theorem ActualWrittenSwitchedField.actual_physical_cutoff_off_support
    {A : ActualSpatialMetricAtlas M} (W : ActualWrittenSwitchedField A)
    (χ : M→ℝ) (x : M) (hx : x∉tsupport χ) :
    W.physicalWeightedAt χ x=0 := by
  let e := A.chart x
  let z := e x
  have xs : x∈e.source := A.memSource x
  have D : Tendsto e.symm (𝓝 z) (𝓝 (e.symm z)) :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source xs))
  have I : e.symm z=x := e.left_inv xs
  rw [I] at D
  have G : ∀ᶠ y in 𝓝 x,y∉tsupport χ := isClosed_closure.isOpen_compl.mem_nhds hx
  have H : χ=ᶠ[𝓝 x](fun _=>(0:ℝ)) := G.mono (fun y hy=>image_eq_zero_of_notMem_tsupport hy)
  have K : (χ ∘ e.symm)=ᶠ[𝓝 z](fun _=>(0:ℝ)) := H.comp_tendsto D
  have F : fderiv ℝ (χ ∘ e.symm) z=fderiv ℝ (fun _ : SpaceModel=>(0:ℝ)) z := K.fderiv_eq
  change fderiv ℝ (χ ∘ e.symm) z=fderiv ℝ (Function.const SpaceModel (0:ℝ)) z at F
  rw [fderiv_const] at F
  have Z (i : Ix3) : normCutSpatialPartial (χ ∘ e.symm) z i=0 := by
    change fderiv ℝ (χ ∘ e.symm) z (endUnitAxis i)=0
    rw [F]
    rfl
  unfold ActualWrittenSwitchedField.physicalWeightedAt
  rw [show χ x=0 from H.self_of_nhds]
  simp only [zero_mul,zero_add,actual_native_spin_dot_as_sum]
  apply Finset.sum_eq_zero
  intro i _
  change normCutSpatialPartial (χ ∘ e.symm) z i * _=0
  rw [Z,zero_mul]

#print axioms ActualWrittenSwitchedField.actual_cutoff_weight_coherent
#print axioms ActualWrittenSwitchedField.actual_physical_cutoff_read_any_chart
#print axioms ActualWrittenSwitchedField.actual_physical_cutoff_off_support
end
end EMClassification.Tod3.SwitchedFlux
