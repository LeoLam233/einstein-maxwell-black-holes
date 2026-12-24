import integration_tod3.PairedFluxActualHorizontalSameDivergence
import integration_tod3.RestActualTrueHarmonicSlice
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford SwitchedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_on_every_true_clock_slice_the_intrinsic_divergence_of_the_coordinate_Hodge_vector_of_an_arbitrary_real_two_form_reads_its_literal_spatial_spacetime_exterior_slot_divided_by_the_same_positive_horizontal_metric_density
    (h:SpatialCov2) (B:Cov2) (τ:ℝ) (x:SpaceModel) 
    (hd:0<(h x).det) (hg:∀i j,DifferentiableAt ℝ (fun z=>h z i j) x)
    (hs:∀ᶠ z in 𝓝 x,(h z).transpose=h z)
    (reg:∀i j,DifferentiableAt ℝ (fun y=>B y i j) (restTimeWrittenSlice τ x)):
    let σ:=restTimeWrittenSlice τ
    let ρ:=actualHorizontalChartDensity h
    let V:=fun y=>horizontalCurvatureDensityRead (ρ y) (fun i j:Ix3=>B (σ y) i.succ j.succ)
    actualHorizontalIntrinsicDivergence h V x=exteriorDerivative B (σ x) (1:Ix4) 2 3/ρ x:=by
  intro σ ρ V
  have rd:DifferentiableAt ℝ ρ x:=(actualHorizontal_density_chart_partial h x 0 hd hg).1
  have rn:ρ x≠0:=(Real.sqrt_pos.mpr hd).ne'
  have near:∀ᶠ y in 𝓝 x,ρ y≠0:=rd.continuousAt.eventually (isOpen_compl_singleton.mem_nhds rn)
  let a:=horizontalCyclicFirst
  let b:=horizontalCyclicSecond
  have sd:DifferentiableAt ℝ σ x:=(rest_time_written_slice_hasFDerivAt τ x).differentiableAt
  have dv(i:Ix3):DifferentiableAt ℝ (fun y=>V y i) x:=by
    have dr:DifferentiableAt ℝ (fun y=>B (σ y) (a i).succ (b i).succ) x:=(reg (a i).succ (b i).succ).comp x sd
    change DifferentiableAt ℝ (fun y=>B (σ y) (a i).succ (b i).succ/ρ y) x
    have inv:DifferentiableAt ℝ (fun y=>(ρ y)⁻¹) x:=rd.inv rn
    apply (dr.mul inv).congr_of_eventuallyEq
    exact Eventually.of_forall (fun y=>show B (σ y) (a i).succ (b i).succ/ρ y=B (σ y) (a i).succ (b i).succ*(ρ y)⁻¹ from div_eq_mul_inv _ _)
  have value(i:Ix3):fderiv ℝ (fun y=>ρ y*V y i) x (horizontalSpatialAxis i)=
      chartPartial (fun z=>B z (a i).succ (b i).succ) (σ x) i.succ:=by
    have v:(fun y=>ρ y*V y i)=ᶠ[𝓝 x](fun y=>B (σ y) (a i).succ (b i).succ):=by
      filter_upwards [near] with y hy
      change ρ y*(B (σ y) (a i).succ (b i).succ/ρ y)=_
      field_simp
    rw [v.fderiv_eq]
    rw [actualHorizontal_axes_same_as_intrinsic]
    exact rest_actual_on_same_slice_spatial_derivative (fun z=>B z (a i).succ (b i).succ) τ x (reg _ _) i
  rw [←actual_horizontal_weak_density_is_true_intrinsic_divergence h V x hd hg hs dv]
  change (∑i:Ix3,fderiv ℝ (fun y=>ρ y*V y i) x (horizontalSpatialAxis i))/ρ x=_
  simp_rw [value];rw [Fin.sum_univ_three]
  rfl

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_on_every_true_clock_slice_the_intrinsic_divergence_of_the_coordinate_Hodge_vector_of_an_arbitrary_real_two_form_reads_its_literal_spatial_spacetime_exterior_slot_divided_by_the_same_positive_horizontal_metric_density
