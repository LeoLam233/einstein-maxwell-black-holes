import integration_tod3.SpinActualSpatialPiolaDivergence

/-! Genuine signed divergence transport for a physical 3D metric
density and vector field. The local constant sign of the actual
Jacobian pays the difference between the oriented cofactor and
the unsigned metric volume. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeSpatialVectorPull (F : SpaceModel→SpaceModel) (V : SpaceModel→Tangent)
    (y : SpaceModel) : Tangent := ((actualSpatialJacobian F y)⁻¹).mulVec (V (F y))

def actualNativeSpatialVolumeCurrent (h : SpatialCov2) (V : SpaceModel→Tangent)
    (x : SpaceModel) : Tangent := actualHorizontalChartDensity h x • V x

theorem actual_spatial_jacobian_det_continuousAt
    (F : SpaceModel→SpaceModel) (x : SpaceModel) (hf : ContDiffAt ℝ 2 F x) :
    ContinuousAt (fun y=>(actualSpatialJacobian F y).det) x := by
  let J := actualSpatialJacobian F
  have D (i j : Ix3) : DifferentiableAt ℝ (fun y=>J y i j) x :=
    (actual_spatial_jacobian_slot_jet F x hf i j).differentiableAt
  have E : (fun y=>(J y).det)=(fun y=>
    J y 0 0*J y 1 1*J y 2 2-J y 0 0*J y 1 2*J y 2 1
    -J y 0 1*J y 1 0*J y 2 2+J y 0 1*J y 1 2*J y 2 0
    +J y 0 2*J y 1 0*J y 2 1-J y 0 2*J y 1 1*J y 2 0) :=
    funext (fun y=>Matrix.det_fin_three (J y))
  change ContinuousAt (fun y=>(J y).det) x
  rw [E]
  apply DifferentiableAt.continuousAt (𝕜:=ℝ)
  exact (((((((D 0 0).mul (D 1 1)).mul (D 2 2)).sub
    (((D 0 0).mul (D 1 2)).mul (D 2 1))).sub
    (((D 0 1).mul (D 1 0)).mul (D 2 2))).add
    (((D 0 1).mul (D 1 2)).mul (D 2 0))).add
    (((D 0 2).mul (D 1 0)).mul (D 2 1))).sub
    (((D 0 2).mul (D 1 1)).mul (D 2 0))

theorem actual_spatial_jacobian_local_constant_sign
    (F : SpaceModel→SpaceModel) (x : SpaceModel) (hf : ContDiffAt ℝ 2 F x)
    (nt : (actualSpatialJacobian F x).det≠0) :
    ∃ s : ℝ,(s=1 ∨ s= -1) ∧
      ∀ᶠ y in 𝓝 x,(actualSpatialJacobian F y).det≠0 ∧
        |(actualSpatialJacobian F y).det|=s*(actualSpatialJacobian F y).det := by
  have C := actual_spatial_jacobian_det_continuousAt F x hf
  rcases lt_or_gt_of_ne nt with N | P
  · refine ⟨-1,Or.inr rfl,?_⟩
    filter_upwards [C.tendsto.eventually (Iio_mem_nhds N)] with y hy
    exact ⟨hy.ne,by rw [abs_of_neg hy,neg_one_mul]⟩
  · refine ⟨1,Or.inl rfl,?_⟩
    filter_upwards [C.tendsto.eventually (Ioi_mem_nhds P)] with y hy
    exact ⟨hy.ne',by rw [abs_of_pos hy,one_mul]⟩

theorem actual_native_spatial_volume_current_at_overlap
    (h : SpatialCov2) (F : SpaceModel→SpaceModel) (V : SpaceModel→Tangent) (x : SpaceModel)
    (hp : 0≤(h (F x)).det) (s : ℝ)
    (nz : (actualSpatialJacobian F x).det≠0)
    (sg : |(actualSpatialJacobian F x).det|=s*(actualSpatialJacobian F x).det) :
    actualNativeSpatialVolumeCurrent (actualNativeSpatialMetricPull h F) (actualNativeSpatialVectorPull F V) x=
      s • actualSpatialPiolaDensity F (actualNativeSpatialVolumeCurrent h V) x := by
  let J := actualSpatialJacobian F x
  let r := actualHorizontalChartDensity h (F x)
  have D : actualHorizontalChartDensity (actualNativeSpatialMetricPull h F) x=|J.det| * r := by
    rw [actual_native_spatial_same_volume_density h F x hp]
    rw [show J.det=(fderiv ℝ F x).det from actual_spatial_transfer_det _]
  change actualHorizontalChartDensity (actualNativeSpatialMetricPull h F) x • (J⁻¹).mulVec (V (F x))=
    s • J.adjugate.mulVec (r • V (F x))
  rw [D,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,smul_smul]
  have K : |J.det| * r*J.det⁻¹=s*r := by
    rw [show |J.det|=s*J.det from sg]
    field_simp [show J.det≠0 from nz]
  rw [K]

theorem actual_native_physical_density_Divergence_rechart
    (h : SpatialCov2) (F : SpaceModel→SpaceModel) (V : SpaceModel→Tangent) (x : SpaceModel)
    (hf : ContDiffAt ℝ 2 F x) (nz : (actualSpatialJacobian F x).det≠0)
    (hp : ∀ᶠ y in 𝓝 x,0≤(h (F y)).det)
    (ud : ∀ j,DifferentiableAt ℝ (fun y=>actualNativeSpatialVolumeCurrent h V y j) (F x)) :
    actualSpatialCoordinateDivergence
      (actualNativeSpatialVolumeCurrent (actualNativeSpatialMetricPull h F) (actualNativeSpatialVectorPull F V)) x=
      |(fderiv ℝ F x).det| * actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent h V) (F x) := by
  obtain ⟨s,_,sh⟩ := actual_spatial_jacobian_local_constant_sign F x hf nz
  let U := actualNativeSpatialVolumeCurrent h V
  let W := actualSpatialPiolaDensity F U
  let P := actualNativeSpatialVolumeCurrent (actualNativeSpatialMetricPull h F) (actualNativeSpatialVectorPull F V)
  have R : P=ᶠ[𝓝 x] (fun y=>s • W y) :=
    (hp.and sh).mono (fun y H=>actual_native_spatial_volume_current_at_overlap h F V y H.1 s H.2.1 H.2.2)
  have fd : DifferentiableAt ℝ F x := hf.differentiableAt (by decide)
  have wd (i : Ix3) : DifferentiableAt ℝ (fun y=>W y i) x := by
    let a := fun j y=>(actualSpatialJacobian F y).adjugate i j*U (F y) j
    have A (j : Ix3) : DifferentiableAt ℝ (a j) x :=
      (actual_spatial_adjugate_slot_differentiable _ _ (fun a b=>
        (actual_spatial_jacobian_slot_jet F x hf a b).differentiableAt) i j).mul
        ((ud j).comp x fd)
    change DifferentiableAt ℝ (fun y=>∑ j : Ix3,a j y) x
    exact DifferentiableAt.fun_sum (fun j _=>A j)
  have E (i : Ix3) : normCutSpatialPartial (fun y=>P y i) x i=
      s*normCutSpatialPartial (fun y=>W y i) x i := by
    have q : (fun y=>P y i)=ᶠ[𝓝 x](fun y=>s*W y i) :=
      R.mono (fun y h=>congrFun h i)
    have c : normCutSpatialPartial (fun _ : SpaceModel=>s) x i=0 := by
      rw [normCutSpatialPartial,(hasFDerivAt_const (𝕜:=ℝ) s x).fderiv]
      rfl
    calc
      _=normCutSpatialPartial (fun y=>s*W y i) x i :=
        congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) q.fderiv_eq
      _=_ := by
        rw [actual_native_spin_scalar_axis_mul _ _ x i (differentiableAt_const s) (wd i),c,zero_mul,zero_add]
  have div : actualSpatialCoordinateDivergence P x=s*actualSpatialCoordinateDivergence W x := by
    unfold actualSpatialCoordinateDivergence
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>E i)
  change actualSpatialCoordinateDivergence P x=_
  rw [div,actual_spatial_Piola_density_divergence F U x hf ud,←mul_assoc,
    ←sh.self_of_nhds.2,show (actualSpatialJacobian F x).det=(fderiv ℝ F x).det
      from actual_spatial_transfer_det _]

#print axioms actual_spatial_jacobian_local_constant_sign
#print axioms actual_native_spatial_volume_current_at_overlap
#print axioms actual_native_physical_density_Divergence_rechart
end
end EMClassification.Tod3.SpinClifford

