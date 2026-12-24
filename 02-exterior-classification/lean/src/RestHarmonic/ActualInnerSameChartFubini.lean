import integration_tod3.RestActualInnerPhysicalCoarea
import integration_tod3.SpinActualSpaceCubeVolume
import integration_tod3.RestActualMassInnerCollarLimit

/-! Same-coordinate inner collar coarea and Fubini. The radial
coordinate is the original first slot of SpaceModel, and its
Lebesgue factor is proved to be the one used by the actual
metric volume. The inner two-area is the physical tangent
minor, and the normal derivative is of the same lapse. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford SpinCompactness Recovery Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

def restMassInnerAxialProductEquiv : SpaceModel ≃ᵐ ℝ×(ℝ×ℝ) :=
  actualSpaceCubeEquiv.trans (MeasurableEquiv.prodAssoc : ((ℝ×ℝ)×ℝ) ≃ᵐ ℝ×(ℝ×ℝ))

theorem rest_mass_actual_inner_axial_product_volume :
    MeasurePreserving restMassInnerAxialProductEquiv (volume : Measure SpaceModel)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
  (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ)).comp
    actual_spaceCubeEquiv_preserves_volume

theorem rest_mass_actual_inner_axial_product_first (s : ℝ) (q : ℝ×ℝ) :
    restMassInnerAxialProductEquiv.symm (s,q) 0=s := by
  have F := congrArg Prod.fst (restMassInnerAxialProductEquiv.apply_symm_apply (s,q))
  exact F

theorem rest_mass_actual_inner_face_pair_reads_same_lapse_normal_derivative
    (h : SpatialCov2) (N : SpaceModel→ℝ) (x : SpaceModel)
    (det : 0<(h x).det) (sym : (h x).transpose=h x) :
    restMassInnerFacePair h (restMassNativeLapseCurrent h N) x =
      N x*(fderiv ℝ N x (WithLp.toLp 2 (restMassInnerFaceUnitNormal h x))) := by
  let ν := restMassInnerFaceUnitNormal h x
  let d := normCutSpatialPartial N x
  let J := restMassNativeLapseCurrent h N
  have H : h x*(h x)⁻¹=1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det.ne')
  have E (j : Ix3) : (∑ i : Ix3,J x i*h x i j)=N x*d j := by
    unfold J restMassNativeLapseCurrent restMassNativeGradient
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    have eq (k : Ix3) :
        (∑ i : Ix3,N x*((h x)⁻¹ i k*normCutSpatialPartial N x k)*h x i j)=
          (N x*d k)*(h x*(h x)⁻¹) j k := by
      rw [Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have S : h x i j=h x j i := congrArg (fun P : SpinRealMatrix=>P j i) sym
      rw [S]
      ring
    simp_rw [eq,H,Matrix.one_apply,mul_ite,mul_one,mul_zero]
    simp
  have R : fderiv ℝ N x (WithLp.toLp 2 ν)=∑ i : Ix3,ν i*d i := by
    conv_lhs => rw [←sum_smul_endUnitAxis (WithLp.toLp 2 ν : SpaceModel)]
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  unfold restMassInnerFacePair
  rw [R,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ i : Ix3,J x i*h x i j*ν j)=N x*(ν j*d j)
  rw [←Finset.sum_mul,E j]
  ring

theorem rest_mass_actual_inner_written_compact_coarea_fubini
    (h : SpatialCov2) (X : SpaceModel→Ix3→ℝ) (χ w : SpaceModel→ℝ)
    (k : ℝ→ℝ) (χread : ∀ x,χ x=k (x 0))
    (K : ∀ s,DifferentiableAt ℝ k s)
    (det : ∀ x,0<(h x).det)
    (pos : ∀ x v : SpaceModel,v≠0→0<spinPhysicalQuadratic (h x) (fun i=>v i))
    (I : Integrable (fun x : SpaceModel=>w x*deriv k (x 0)*
      (restMassInnerFaceArea h x*restMassInnerFacePair h X x)) volume) :
    (∫ x : SpaceModel,w x*(∑ i : Ix3,normCutSpatialPartial χ x i*
      (actualHorizontalChartDensity h x*X x i)))=
      ∫ s : ℝ,deriv k s*(∫ q : ℝ×ℝ,
        (let y := restMassInnerAxialProductEquiv.symm (s,q);
          w y*(restMassInnerFaceArea h y*restMassInnerFacePair h X y))
            ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  let b := restMassInnerAxialProductEquiv
  let f := fun x : SpaceModel=>w x*deriv k (x 0)*
    (restMassInnerFaceArea h x*restMassInnerFacePair h X x)
  let f' := f ∘ b.symm
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have C (x : SpaceModel) : w x*(∑ i : Ix3,normCutSpatialPartial χ x i*
      (actualHorizontalChartDensity h x*X x i))=f x := by
    have C := rest_mass_actual_inner_coarea_current_before_true_integration h X k x (det x)
      (fun v hv=>by
        apply pos x (WithLp.toLp 2 v)
        intro h0
        apply hv
        funext i
        exact congrArg (fun a : SpaceModel=>a i) h0) (K (x 0))
    rw [show χ=(fun y=>k (y 0)) from funext χread,C]
    exact (mul_assoc _ _ _).symm
  simp_rw [C]
  have M := rest_mass_actual_inner_axial_product_volume
  have C₁ : (f' ∘ b)=f := funext (fun x=>congrArg f (b.symm_apply_apply x))
  have J : (∫ x,(f' ∘ b) x)=(∫ y,f' y ∂(volume : Measure ℝ).prod μ) :=
    M.integral_comp b.measurableEmbedding f'
  rw [C₁] at J
  rw [J]
  have I₀ : Integrable (f' ∘ b) volume := by rw [C₁]; exact I
  have F : Integrable f' ((volume : Measure ℝ).prod μ) :=
    (M.integrable_comp_emb b.measurableEmbedding).mp I₀
  rw [integral_prod _ F]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  change (∫ q, f' (s,q) ∂μ)=_
  have R (q : ℝ×ℝ) :
      f' (s,q)=deriv k s*
        (let y := b.symm (s,q);w y*(restMassInnerFaceArea h y*restMassInnerFacePair h X y)) := by
    let y := b.symm (s,q)
    change w y*deriv k (y 0)*(restMassInnerFaceArea h y*restMassInnerFacePair h X y)=_
    rw [show y 0=s from rest_mass_actual_inner_axial_product_first s q]
    ring
  simp_rw [R,integral_const_mul]
  rfl

#print axioms rest_mass_actual_inner_axial_product_volume
#print axioms rest_mass_actual_inner_face_pair_reads_same_lapse_normal_derivative
#print axioms rest_mass_actual_inner_written_compact_coarea_fubini
end
end EMClassification.Tod3.RestHarmonic
