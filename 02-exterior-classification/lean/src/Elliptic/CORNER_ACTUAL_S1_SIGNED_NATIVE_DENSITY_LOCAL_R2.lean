import TOD4_CORNER_ACTUAL_S1_SIGNED_NATIVE_DENSITY_OVERLAP

/-! The actual Piola vector has local smoothness and the exact
same physical divergence in every chosen source chart. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory
open Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem smooth3sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (O : Set SpaceModel) (v : Ix3→SpaceModel→V)
    (h : ∀ i,ContDiffOn ℝ ∞ (v i) O) :
    ContDiffOn ℝ ∞ (fun y=>∑ i,v i y) O := by
  simpa only [Fin.sum_univ_three] using ((h 0).add (h 1)).add (h 2)

theorem actualOriginalProjection_local_signed_Piola_coefficients_are_smooth
    (O : Set SpaceModel) (Oo : IsOpen O) (P : SpaceModel→SpaceModel)
    (J : SpaceModel→Tangent) (Psmooth : ContDiffOn ℝ ∞ P O)
    (Jsmooth : ∀ j,ContDiff ℝ ∞ (fun y=>J y j)) (i : Ix3) :
    ContDiffOn ℝ ∞ (fun y=>actualSpatialPiolaDensity P J y i) O := by
  have jd (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>actualSpatialJacobian P y a b) O := by
    let r : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) a
    simp_rw [actualSpatialJacobian,actual_spatial_transfer_axis]
    change ContDiffOn ℝ ∞ (fun y=>r (fderiv ℝ P y (endUnitAxis b))) O
    have H := (Psmooth.fderiv_of_isOpen Oo (m:=∞) (by simp)).clm_apply
      (contDiffOn_const (c:=endUnitAxis b))
    exact r.contDiff.comp_contDiffOn H
  have ad (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>(actualSpatialJacobian P y).adjugate a b) O := by
    rw [show (fun y=>(actualSpatialJacobian P y).adjugate a b)=_ from
      funext (fun y=>actual_spatial_positive_adjugate_cyclic (actualSpatialJacobian P y) a b)]
    exact ((jd _ _).mul (jd _ _)).sub ((jd _ _).mul (jd _ _))
  change ContDiffOn ℝ ∞
    (fun y=>∑ j : Ix3,(actualSpatialJacobian P y).adjugate i j*J (P y) j) O
  exact smooth3sum O _ (fun j=>(ad i j).mul ((Jsmooth j).comp_contDiffOn Psmooth))

theorem actualOriginalProjection_local_signed_Piola_vector_is_smooth
    (O : Set SpaceModel) (Oo : IsOpen O) (h : SpatialCov2)
    (P : SpaceModel→SpaceModel) (J : SpaceModel→Tangent)
    (Psmooth : ContDiffOn ℝ ∞ P O) (Jsmooth : ∀ j,ContDiff ℝ ∞ (fun y=>J y j))
    (hsmooth : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) O)
    (pos : ∀ y∈O,0<(h y).det) :
    ContDiffOn ℝ ∞ (actualOriginalSignedPiolaVector h P J) O := by
  let ρ := actualHorizontalChartDensity h
  let V := actualOriginalSignedPiolaVector h P J
  have C : ContDiffOn ℝ ∞ ρ O :=
    (actualMatrix_det_contDiffOn O h hsmooth).sqrt (fun y Y=>(pos y Y).ne')
  have ip : ContDiffOn ℝ ∞ (fun y=>(ρ y)⁻¹) O :=
    C.inv (fun y Y=>(Real.sqrt_pos.2 (pos y Y)).ne')
  have s (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>V y i) O := by
    change ContDiffOn ℝ ∞ (fun y=>(ρ y)⁻¹*actualSpatialPiolaDensity P J y i) O
    exact ip.mul (actualOriginalProjection_local_signed_Piola_coefficients_are_smooth O Oo P J Psmooth Jsmooth i)
  have E : V=(fun y=>∑ i : Ix3,V y i • endUnitAxis i) :=
    funext (fun y=>(sum_smul_endUnitAxis (V y)).symm)
  change ContDiffOn ℝ ∞ V O
  rw [E]
  exact smooth3sum O _ (fun i=>(s i).smul contDiffOn_const)

theorem actualOriginalProjection_local_signed_divergence_is_same_physical_scalar
    (O : Set SpaceModel) (Oo : IsOpen O) (h : SpatialCov2) (P : SpaceModel→SpaceModel)
    (J : SpaceModel→Tangent) (Psmooth : ContDiffOn ℝ ∞ P O)
    (Jsmooth : ∀ j,ContDiff ℝ ∞ (fun y=>J y j))
    (pos : ∀ y∈O,0<(h y).det) (x : SpaceModel) (X : x∈O) :
    actualSpatialCoordinateDivergence
      (fun y=>actualHorizontalChartDensity h y •
        (fun i=>actualOriginalSignedPiolaVector h P J y i)) x=
      actualHorizontalChartDensity h x *
        actualOriginalSignedPiolaScalar h P (actualSpatialCoordinateDivergence J) x := by
  let ρ := actualHorizontalChartDensity h
  let V := actualOriginalSignedPiolaVector h P J
  have E (i : Ix3) : (fun y=>ρ y * V y i)=ᶠ[𝓝 x]
      (fun y=>actualSpatialPiolaDensity P J y i) := by
    filter_upwards [Oo.eventually_mem X] with y Y
    have N : ρ y≠0 := (Real.sqrt_pos.2 (pos y Y)).ne'
    change ρ y * ((ρ y)⁻¹ * actualSpatialPiolaDensity P J y i)=_
    rw [←mul_assoc,mul_inv_cancel₀ N,one_mul]
  have hC := (Psmooth x X).contDiffAt (Oo.mem_nhds X)
  have Z := actual_spatial_Piola_density_divergence P J x (hC.of_le (by simp))
    (fun j=>(Jsmooth j).differentiable (by simp) (P x))
  have N : ρ x≠0 := (Real.sqrt_pos.2 (pos x X)).ne'
  calc
    _ = actualSpatialCoordinateDivergence (actualSpatialPiolaDensity P J) x := by
      unfold actualSpatialCoordinateDivergence normCutSpatialPartial
      apply Finset.sum_congr rfl
      intro i _
      change fderiv ℝ (fun y=>ρ y*V y i) x (endUnitAxis i)=_
      rw [(E i).fderiv_eq]
    _ = _ := by
      rw [Z]
      unfold actualOriginalSignedPiolaScalar
      change _=ρ x * (_/ρ x)
      field_simp [N]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalProjection_local_signed_Piola_coefficients_are_smooth
#print axioms EMClassification.Tod4.actualOriginalProjection_local_signed_Piola_vector_is_smooth
#print axioms EMClassification.Tod4.actualOriginalProjection_local_signed_divergence_is_same_physical_scalar
