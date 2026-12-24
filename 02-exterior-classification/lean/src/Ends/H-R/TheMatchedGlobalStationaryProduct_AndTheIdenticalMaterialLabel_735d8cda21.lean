import integration_tod3.RestActualOriginalPhysicalEndReceipt
namespace EMClassification.C30RSeatEnds
open Set ClassificationInput Tod3.RestHarmonic
open scoped Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Straight in the original product, not just equal after projection: translating
a specified model event by any real stationary time is the genuine event with
the same material label in the matched global product. -/
theorem the_true_zero_cut_of_each_final_physical_end_model_reads_the_identical_event_on_its_original_stationary_orbit_for_every_real_global_time
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 (N:RestActualOriginalPhysicalEndReceipt H τ)(time:M→ℝ)
 (read:∀p:H.actualOutsideOpen,N.product.symm p=(time p.val,H.actualOrbitProjection p))
 {Y:Type*}(a:ℝ)(q:ℝ→Y→OrbitSpace H.flow H.outside)(write:ℝ→Y→M)
 (zero:∀s>a,∀y,∃hp:write s y∈H.outside,
    q s y=H.actualOrbitProjection ⟨write s y,hp⟩ ∧ time (write s y)=0) :
 ∀s>a,∀y,∀v:ℝ,(N.product (v,q s y)).val=H.flow.eval v (write s y) ∧
    time (H.flow.eval v (write s y))=v ∧
    ∃hp:H.flow.eval v (write s y)∈H.outside,
      H.actualOrbitProjection ⟨H.flow.eval v (write s y),hp⟩=q s y:=by
  intro s hs y v
  obtain ⟨hp,hq,hz⟩:=zero s hs y
  let p:H.actualOutsideOpen:=⟨write s y,hp⟩
  have b:N.product.symm p=(0,q s y):=by
    rw [read p]
    exact Prod.ext hz hq.symm
  have b₀:N.product (0,q s y)=p:=
    (congrArg N.product b.symm).trans (N.product.apply_symm_apply p)
  have actual:(N.product (v,q s y)).val=H.flow.eval v (write s y):=by
    rw [N.flow v (q s y),b₀]
  have r:=congrArg (fun z:ℝ×OrbitSpace H.flow H.outside=>z.1) (read (N.product (v,q s y)))
  rw [N.product.symm_apply_apply] at r
  have t:time (N.product (v,q s y)).val=v:=r.symm
  refine ⟨actual,?_,?_⟩
  · rw [←actual];exact t
  · have hpos:H.flow.eval v (write s y)∈H.outside:=actual ▸ (N.product (v,q s y)).property
    refine ⟨hpos,?_⟩
    have qeq:(⟨H.flow.eval v (write s y),hpos⟩:H.actualOutsideOpen)=N.product (v,q s y):=Subtype.ext actual.symm
    rw [qeq,N.orbit]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_zero_cut_of_each_final_physical_end_model_reads_the_identical_event_on_its_original_stationary_orbit_for_every_real_global_time
