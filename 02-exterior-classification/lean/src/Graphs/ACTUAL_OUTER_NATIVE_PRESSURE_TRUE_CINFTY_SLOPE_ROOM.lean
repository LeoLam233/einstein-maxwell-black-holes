import TOD4_GRAPH_ACTUAL_OUTER_SAME_PHYSICAL_PRESSURE_ANNULAR_DILATION_R2
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2

open Set Filter Function Matrix
open scoped Topology Matrix ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section
private theorem actualOuter_pressure_finite_coordinate_sum_smooth
    (O : Set (SpaceModel×SpaceModel)) {ι : Type*} [Fintype ι]
    (f : ι→(SpaceModel×SpaceModel)→ℝ)
    (H : ∀ i,ContDiffOn ℝ ∞ (f i) O) :
    ContDiffOn ℝ ∞ (fun z=>∑ i, f i z) O := by
  classical
  have sumS (s : Finset ι) : ContDiffOn ℝ ∞ (fun z=>∑ i∈s,f i z) O := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)))
    | @insert i S I IH => simp only [Finset.sum_insert I]; exact (H i).add IH
  exact sumS Finset.univ

/-- Smoothness on the actual positive pressure room, with all
coefficients read in the original orbit chart and full
slope-type variable retained. -/
theorem actualOuter_native_pressure_coefficients_are_smooth_in_same_annular_room
    (γ : SpatialCov2) (Λ σ : SpaceModel→ℝ) (θ : SpaceModel→Ix3→ℝ)
    (O : Set (SpaceModel×SpaceModel)) (U : Set SpaceModel)
    (into : MapsTo Prod.fst O U)
    (γs : ∀ i j,ContDiffOn ℝ ∞ (fun x=>γ x i j) U)
    (γ0 : ∀ x∈U,0<(γ x).det)
    (Ls : ContDiffOn ℝ ∞ Λ U) (Ss : ContDiffOn ℝ ∞ σ U)
    (Ts : ∀ i,ContDiffOn ℝ ∞ (fun x=>θ x i) U) :
    let q := fun z : SpaceModel×SpaceModel=>actualOuterNativePressureNormSquare (γ z.1)
      (Λ z.1) (σ z.1) (θ z.1) (fun i=>z.2 i)
    let F := fun (i : Ix3) (z : SpaceModel×SpaceModel)=>actualOuterNativePressureRow (γ z.1)
      (Λ z.1) (σ z.1) (θ z.1) (fun j=>z.2 j) i
    ContDiffOn ℝ ∞ q O ∧
    ((∀ z∈O,0<1-q z)→∀ i,ContDiffOn ℝ ∞ (F i) O) := by
  intro q F
  let p := fun z : SpaceModel×SpaceModel=> (fun i=>z.2 i)+θ z.1
  let A := fun z : SpaceModel×SpaceModel=>γ z.1
  let b := fun z=> (A z)⁻¹ *ᵥ p z
  have fs : ContDiffOn ℝ ∞ (Prod.fst : SpaceModel×SpaceModel→SpaceModel) O := contDiff_fst.contDiffOn
  have ps (i : Ix3) : ContDiffOn ℝ ∞ (fun z=>p z i) O := by
    let L : SpaceModel→L[ℝ]ℝ := EuclideanSpace.proj i
    exact (L.contDiff.comp contDiff_snd).contDiffOn.add ((Ts i).comp fs into)
  have As (i j : Ix3) : ContDiffOn ℝ ∞ (fun z=>(A z)⁻¹ i j) O :=
    ((actualMatrix_inverse_coefficient_contDiffOn U γ γs (fun x X=>(γ0 x X).ne') i j).comp fs into)
  have bs (i : Ix3) : ContDiffOn ℝ ∞ (fun z=>b z i) O := by
    change ContDiffOn ℝ ∞ (fun z=>∑ j : Ix3,(A z)⁻¹ i j*p z j) O
    exact actualOuter_pressure_finite_coordinate_sum_smooth O _ (fun j=>(As i j).mul (ps j))
  have qs : ContDiffOn ℝ ∞ q O := by
    change ContDiffOn ℝ ∞ (fun z=>(Λ z.1)^2*(σ z.1)^2*(∑ i : Ix3,p z i*b z i)) O
    exact (((Ls.comp fs into).pow 2).mul ((Ss.comp fs into).pow 2)).mul
      (actualOuter_pressure_finite_coordinate_sum_smooth O _ (fun i=>(ps i).mul (bs i)))
  refine ⟨qs,fun P i=>?_⟩
  have detS : ContDiffOn ℝ ∞ (fun z=>Real.sqrt (γ z.1).det) O :=
    ((actualMatrix_det_contDiffOn U γ γs).sqrt (fun x X=>(γ0 x X).ne')).comp fs into
  have prS : ContDiffOn ℝ ∞ (fun z=>Real.sqrt (1-q z)) O :=
    (contDiffOn_const.sub qs).sqrt (fun z Z=>(P z Z).ne')
  exact (detS.mul ((Ss.comp fs into).div prS (fun z Z=>(Real.sqrt_pos.mpr (P z Z)).ne'))).mul (bs i)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_native_pressure_coefficients_are_smooth_in_same_annular_room