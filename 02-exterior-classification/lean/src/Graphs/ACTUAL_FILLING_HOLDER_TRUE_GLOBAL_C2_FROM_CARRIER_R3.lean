import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRUE_NORMED_R2
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_REAL_FULL_JET_R9
import TOD4_GRAPH_APPENDIX_ACTUAL_AXIS_SMOOTH_RECOMPOSE_R2

/-! The closed zero-normalized chart carrier consists of
actual C² physical heights. The axis tests supply the
derivatives and their Hölder continuity is carried by the
same stored slots. The finite interior cover is used on B,
not to choose another representative. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section

theorem actualFilling_holder_written_scalar_continuous_on_core
    {S : Set SpaceModel} (α : ℝ) (f : actualGraphHolderSubmodule S α) :
    ContinuousOn (actualFillingHolderWriteValue α f) S := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have E : S.domRestrict (actualFillingHolderWriteValue α f)=f.val.1 := by
    funext y
    change actualFillingHolderWriteValue α f y.val=f.val.1 y
    rw [actualFillingHolderWriteValue,dite_eq_left y.property]
  rw [E]
  exact f.val.1.continuous

theorem actualFilling_holder_true_written_C2_from_closed_chart_tests
    {S : Set SpaceModel} (α : ℝ) (α₀ : 0<α) (u : ActualFillingClosedHolderJet S α) :
    ContDiffOn ℝ 2 (actualFillingHolderWriteValue α u.val.1) (interior S) := by
  let O : Opens SpaceModel := ⟨interior S,isOpen_interior⟩
  let f := actualFillingHolderWriteValue α u.val.1
  let G := fun i=>actualFillingHolderWriteValue α (actualFillingLocalHolderFirst S α i u.val)
  let H := fun i j=>actualFillingHolderWriteValue α (actualFillingLocalHolderSecond S α i j u.val)
  have D (x : SpaceModel) (hx : x∈O) :
      HasFDerivAt f (actualGraphDerivativeAssemble (fun y i=>G i y) x) x ∧
      ∀ i,HasFDerivAt (G i) (actualGraphDerivativeAssemble (fun y j=>H i j y) x) x :=
    actualFilling_closed_holder_chart_full_differentials α α₀ u x hx
  have axis (v : SpaceModel→ℝ) (J : SpaceModel→Ix3→ℝ) (x : SpaceModel)
      (h : HasFDerivAt v (actualGraphDerivativeAssemble J x) x) (i : Ix3) :
      actualGraphAxisDerivative i v x=J x i := by
    change (fderiv ℝ v x) (endUnitAxis i)=J x i
    rw [h.fderiv,actualGraphDerivativeAssemble_reads,Finset.sum_eq_single i]
    · rw [show endUnitAxis i i=1 from by simp [endUnitAxis],one_mul]
    · intro j _ hj
      rw [show endUnitAxis i j=0 from by simp [endUnitAxis,Ne.symm hj],zero_mul]
    · simp
  have hD (i j : Ix3) : ContinuousOn (H i j) O :=
    (actualFilling_holder_written_scalar_continuous_on_core α _).mono interior_subset
  have gC (i : Ix3) : ContDiffOn ℝ 1 (G i) O := by
    rw [show (1:WithTop ENat)=0+1 by simp]
    apply actualGraph_recompose_all_axes_local_regular O (G i) 0 (by decide)
      (fun x hx=>((D x hx).2 i).differentiableAt.differentiableWithinAt)
    intro j
    exact (contDiffOn_zero.mpr (hD i j)).congr (fun x hx=>axis (G i) _ x ((D x hx).2 i) j)
  rw [show (2:WithTop ENat)=1+1 by norm_num]
  apply actualGraph_recompose_all_axes_local_regular O f 1 (by decide)
    (fun x hx=>(D x hx).1.differentiableAt.differentiableWithinAt)
  intro i
  exact (gC i).congr (fun x hx=>axis f _ x (D x hx).1 i)

variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

set_option maxHeartbeats 1700000 in
theorem actualFilling_holder_carrier_is_same_physical_C2_height
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (α₀ : 0<α)
    (he : ∀ i,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart i) (A.chart i).source)
    (x₀ : B) (u : ActualFillingNormalizedHolderDomain A α x₀) :
    ContMDiff CutModel 𝓘(ℝ) 2 (u.val.1 : B→ℝ) := by
  intro x
  obtain ⟨i,ix,iy⟩ := A.cover x
  let e := A.chart i
  let D := e.source∩e ⁻¹' interior (A.core i)
  let f := actualFillingHolderWriteValue α ((u.val.2 i).val.1)
  have dO : IsOpen D := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_interior
  have dx : x∈D := ⟨ix,iy⟩
  have W : ContMDiffOn CutModel 𝓘(ℝ) 2 (f∘e) D :=
    (contMDiffOn_iff_contDiffOn.mpr (actualFilling_holder_true_written_C2_from_closed_chart_tests α α₀ (u.val.2 i))).comp
      (((he i).of_le (by simp)).mono inter_subset_left) (fun _ h=>h.2)
  have R := (actualFilling_holder_domain_same_physical_reads A α x₀ u).2
  have E : (u.val.1 : B→ℝ)=ᶠ[𝓝 x] f∘e := by
    filter_upwards [dO.eventually_mem dx] with y hy
    have Y : e y∈A.core i := interior_subset hy.2
    have H := R i ⟨e y,Y⟩
    rw [e.left_inv hy.1] at H
    change u.val.1 y=f (e y)
    simpa only [f,actualFillingHolderWriteValue,dite_eq_left Y] using H
  exact (W.contMDiffAt (dO.mem_nhds dx)).congr_of_eventuallyEq E

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_holder_true_written_C2_from_closed_chart_tests
#print axioms EMClassification.Tod4.actualFilling_holder_carrier_is_same_physical_C2_height