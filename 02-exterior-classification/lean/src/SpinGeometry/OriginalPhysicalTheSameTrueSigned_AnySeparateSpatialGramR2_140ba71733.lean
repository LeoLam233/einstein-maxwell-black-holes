import C30RSeatSpin.OriginalPhysicalTheSameLocalOddFiniteGraphPaysItsActualCopyMetricAndNegativeCrossingWithoutAnyOffRoomParityR2
import TOD4_GRAPH_ACTUAL_WRITTEN_INDUCED_METRIC_R2

/-! The actual signed finite graph and its same physical Lorentz tensor
construct their own regular metric room. The three-dimensional smooth
Gram and its determinant are not separately given, and neither is the
isometry to the reflected room. Its only inputs are the physical open
chart, the true odd graph and its own timelike normal in that tensor. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

theorem the_actual_signed_finite_spacetime_graph_gives_its_own_smooth_positive_spatial_room_and_its_literal_physical_reflection
    {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X SpaceModel) (ρ : X≃ₜ X)
    (keep : ∀ x∈e.source,ρ x∈e.source)
    (coord : ∀ x∈e.source,e (ρ x)=actualGraphFaceReflect (e x))
    (G : Cov2) (w : SpaceModel→ℝ) (O : Set SpaceTimeModel)
    (gs : ∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)
    (ws : ContDiffOn ℝ ∞ w e.target)
    (n : SpaceModel→SpaceTimeModel) :
    let J := actualStationaryGraphWrittenInclusion w
    let h := actualStationaryGraphWrittenMetric G w
    MapsTo J e.target O →
    (∀ y∈e.target,actualGraphFaceMetricPull G (J y)=G (J y)) →
    (∀ y∈e.target,w (actualGraphFaceReflect y)= -w y) →
    (∀ y∈e.target,∃ A : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ u v,chartB G (J y) u v=graphMinkowskiPair (A u) (A v)) →
    (∀ y∈e.target,chartB G (J y) (n y) (n y)= -1 ∧
      ∀ v,chartB G (J y) (n y) (fderiv ℝ J y v)=0) →
    ∃ K : ActualSpinMetricDoubleRoom X,
      K.chart=e ∧ K.gram=h ∧
      (∀ y∈e.target,∀ i j,h y i j=h y j i) ∧
      (∀ y∈e.target,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) ∧
      ∀ x∈K.chart.source,K.compatibleAt (K.copy ρ) x ∧
        (actualSpatialTransferMatrix (fderiv ℝ (K.chart ∘ ρ ∘ K.chart.symm) (K.chart x))).det= -1 := by
  intro J h into iso odd Lor nor
  have Js : ContDiffOn ℝ ∞ J e.target :=
    actualAxisRepack.symm.contDiff.comp_contDiffOn (ws.prodMk contDiffOn_id)
  have ds : ContDiffOn ℝ ∞ (fderiv ℝ J) e.target := Js.fderiv_of_isOpen e.open_target (by simp)
  have d (y : SpaceModel) (hy:y∈e.target) : DifferentiableAt ℝ w y :=
    (ws.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have sym (y : SpaceModel) (hy:y∈e.target) (i j:Ix3) : h y i j=h y j i := by
    obtain ⟨A,read⟩ := Lor y hy
    change chartB G (J y) (fderiv ℝ J y (endUnitAxis i)) (fderiv ℝ J y (endUnitAxis j))=
      chartB G (J y) (fderiv ℝ J y (endUnitAxis j)) (fderiv ℝ J y (endUnitAxis i))
    rw [read,read]
    unfold graphMinkowskiPair
    simp only [mul_comm]
  have hp (y : SpaceModel) (hy:y∈e.target) (v:Tangent) (hv:v≠0) :
      0<spinPhysicalQuadratic (h y) v := by
    let u : SpaceModel := WithLp.toLp 2 v
    have hu : u≠0 := fun z=>hv (funext (fun i=>congrArg (fun a : SpaceModel=>a i) z))
    obtain ⟨A,read⟩ := Lor y hy
    have p := actualStationaryGraph_written_metric_positive_of_same_normal G w y (d y hy)
      A read (n y) (nor y hy).1 (nor y hy).2 u hu
    have q : endMatrixPair (h y) u u=spinPhysicalQuadratic (h y) v := by
      simp only [endMatrixPair,spinPhysicalQuadratic,Matrix.mulVec_apply,dotProduct,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [show u i=v i from rfl,show u j=v j from rfl]
    exact q ▸ p
  have hSmooth (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>h y i j) e.target := by
    let U (y : SpaceModel) := fderiv ℝ J y (endUnitAxis i)
    let V (y : SpaceModel) := fderiv ℝ J y (endUnitAxis j)
    have uS : ContDiffOn ℝ ∞ U e.target := ds.clm_apply (g:=fun _=>endUnitAxis i) contDiffOn_const
    have vS : ContDiffOn ℝ ∞ V e.target := ds.clm_apply (g:=fun _=>endUnitAxis j) contDiffOn_const
    have us (a : Ix4) : ContDiffOn ℝ ∞ (fun y=>U y a) e.target := by
      let f : SpaceTimeModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix4=>ℝ) a
      change ContDiffOn ℝ ∞ (f ∘ U) e.target
      exact f.contDiff.comp_contDiffOn uS
    have vs (a : Ix4) : ContDiffOn ℝ ∞ (fun y=>V y a) e.target := by
      let f : SpaceTimeModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix4=>ℝ) a
      change ContDiffOn ℝ ∞ (f ∘ V) e.target
      exact f.contDiff.comp_contDiffOn vS
    have g (a b : Ix4) : ContDiffOn ℝ ∞ (fun y=>G (J y) a b) e.target := (gs a b).comp Js into
    change ContDiffOn ℝ ∞ (fun y=>chartB G (J y) (U y) (V y)) e.target
    simp only [chartB_eval]
    apply ContDiffOn.sum
    intro a _
    apply ContDiffOn.sum
    intro b _
    first
    | exact ((g a b).mul (us a)).mul (vs b)
    | exact (g a b).mul ((us a).mul (vs b))
    | exact ((us a).mul (g a b)).mul (vs b)
    | exact (us a).mul ((g a b).mul (vs b))
  let K : ActualSpinMetricDoubleRoom X := {
    chart:=e,gram:=h,smooth:=hSmooth,
    positive:=fun y hy=>by
      obtain ⟨gram,det⟩ := actual_spin_coframe_gram_positive (h y) (sym y hy) (hp y hy)
      rw [←gram,Matrix.det_mul,Matrix.det_transpose]
      exact mul_pos det det }
  exact ⟨K,rfl,rfl,sym,hp,
    the_true_signed_regular_finite_graph_needs_only_its_actual_open_room_parity_to_pay_the_same_copied_Gram_and_negative_normal_determinant
      K ρ keep coord G w (fun _ _=>rfl) iso odd d⟩

#print axioms the_actual_signed_finite_spacetime_graph_gives_its_own_smooth_positive_spatial_room_and_its_literal_physical_reflection
end
end EMClassification.Tod3.SpinEnd
