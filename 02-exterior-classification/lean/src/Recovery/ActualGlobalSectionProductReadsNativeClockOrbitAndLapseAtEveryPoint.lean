import integration_tod3.RecoveryActualSameGlobalMaximalSectionProducesTrueMPClock

/-! Before any MP model is selected, the original Killing product and the
chosen physical section fix an actual ambient clock and orbit-lapse on
the whole DOC. A developed chart registered on translates therefore has
these same scalar and spatial labels at every original point. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford MPCenters
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def actualRecoveryExtendDOC (H:ClassificationInput (M:=M) (S:=S)) {V:Type*} (a:V) (f:H.actualOutsideOpen→V) (x:M):V := by
  classical
  exact if h:x∈H.outside then f ⟨x,h⟩ else a

theorem actual_recovery_extended_DOC_read_on_its_physical_source (H:ClassificationInput (M:=M) (S:=S))
    {V:Type*} (a:V) (f:H.actualOutsideOpen→V) (x:H.actualOutsideOpen) :
    actualRecoveryExtendDOC H a f x.val=f x := by classical exact dite_eq_left x.property

def actualRecoveryOriginalSectionClock (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) : M→ℝ :=
  actualRecoveryExtendDOC H 0 fun x=>D.a*((D.product.symm x).1-(D.product.symm (σ (H.actualOrbitProjection x))).1)

def actualRecoveryOriginalOrbitLapse (H:ClassificationInput (M:=M) (S:=S)) (u:OrbitSpace H.flow H.outside→ℝ) : M→ℝ :=
  actualRecoveryExtendDOC H 1 fun x=>Real.exp (u (H.actualOrbitProjection x))

def actualRecoveryOriginalNativeOrbitRead (H:ClassificationInput (M:=M) (S:=S))
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (q:OrbitSpace H.flow H.outside) : M→SpaceModel :=
  actualRecoveryExtendDOC H 0 fun x=>A.chart q (H.actualOrbitProjection x)

theorem actual_recovery_original_product_and_section_give_actual_elapsed_Killing_time
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q) (x:H.actualOutsideOpen) :
    let q:=H.actualOrbitProjection x
    let t:=(D.product.symm x).1-(D.product.symm (σ q)).1
    H.flow.eval t (σ q).val=x.val := by
  intro q t
  have coords (z:H.actualOutsideOpen) : (D.product.symm z).2=H.actualOrbitProjection z := by
    have b:=D.orbit (D.product.symm z).1 (D.product.symm z).2
    rw [Prod.mk.eta,D.product.apply_symm_apply] at b
    exact b.symm
  have prod (r:H.actualOutsideOpen) (hq:H.actualOrbitProjection r=q) :
      D.product ((D.product.symm r).1,q)=r := by
    have e:((D.product.symm r).1,q)=D.product.symm r:=Prod.ext rfl ((coords r).trans hq).symm
    rw [e,D.product.apply_symm_apply]
  have ss := congrArg Subtype.val (prod (σ q) (sect q))
  have xx := congrArg Subtype.val (prod x rfl)
  rw [D.flow] at ss xx
  calc
    _=H.flow.eval (t+(D.product.symm (σ q)).1) (D.product (0,q)).val := by rw [←ss,H.flow.add]
    _=H.flow.eval (D.product.symm x).1 (D.product (0,q)).val := by rw [show t+(D.product.symm (σ q)).1=(D.product.symm x).1 by unfold t;ring]
    _=_ := xx

theorem actual_recovery_constructed_chart_reads_original_section_clock_and_orbit_everywhere
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q)
    {V:Set SpaceTimeModel} (C:ChartDiffeo H.outside V) (e:OrbitSpace H.flow H.outside→SpaceModel)
    (clock:∀q t,C.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (e q)) (x:H.actualOutsideOpen) :
    C.toFun x.val=restTimeWrittenSlice (actualRecoveryOriginalSectionClock H D σ x.val) (e (H.actualOrbitProjection x)) ∧
    C.toFun x.val 0=actualRecoveryOriginalSectionClock H D σ x.val ∧
    actualSingleCoulombSpatialProjection (C.toFun x.val)=e (H.actualOrbitProjection x) := by
  let q:=H.actualOrbitProjection x
  let t:=(D.product.symm x).1-(D.product.symm (σ q)).1
  have rt:H.flow.eval t (σ q).val=x.val:=actual_recovery_original_product_and_section_give_actual_elapsed_Killing_time H D σ sect x
  have tc : actualRecoveryOriginalSectionClock H D σ x.val=D.a*t:=actual_recovery_extended_DOC_read_on_its_physical_source H _ _ x
  have eq:=clock q t
  rw [rt,←tc] at eq
  refine ⟨eq,?_,?_⟩
  · rw [eq];exact (rest_time_written_slice_reads _ _ 0).1
  · rw [eq];exact rest_actual_graph_projection_slice _ _

theorem actual_recovery_derived_physical_lapse_reciprocal_equals_same_model_at_every_original_point
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q)
    {k:ℕ} (P:MPCenters k) (C:ChartDiffeo H.outside (MPregion P)) (e:OrbitSpace H.flow H.outside→SpaceModel)
    (u:OrbitSpace H.flow H.outside→ℝ) (same:∀q,P.mpActualSameEuclideanHarmonicDeviation (e q)=(Real.exp (u q))⁻¹)
    (clock:∀q t,C.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (e q)) :
    ∀x∈H.outside,0<actualRecoveryOriginalOrbitLapse H u x ∧ (actualRecoveryOriginalOrbitLapse H u x)⁻¹=
      P.mpActualSameEuclideanHarmonicDeviation (actualSingleCoulombSpatialProjection (C.toFun x)) := by
  intro x hx
  let z:H.actualOutsideOpen:=⟨x,hx⟩
  have n:actualRecoveryOriginalOrbitLapse H u x=Real.exp (u (H.actualOrbitProjection z)):=actual_recovery_extended_DOC_read_on_its_physical_source H _ _ z
  have r:=actual_recovery_constructed_chart_reads_original_section_clock_and_orbit_everywhere H D σ sect C e clock z
  rw [n,show actualSingleCoulombSpatialProjection (C.toFun x)=e (H.actualOrbitProjection z) from r.2.2,same]
  exact ⟨Real.exp_pos _,rfl⟩

#print axioms actual_recovery_original_product_and_section_give_actual_elapsed_Killing_time
#print axioms actual_recovery_constructed_chart_reads_original_section_clock_and_orbit_everywhere
#print axioms actual_recovery_derived_physical_lapse_reciprocal_equals_same_model_at_every_original_point
end
end EMClassification.Tod3.Recovery