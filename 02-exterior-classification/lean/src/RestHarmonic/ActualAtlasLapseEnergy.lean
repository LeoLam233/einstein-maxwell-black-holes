import integration_tod3.RestActualAtlasLapseCurrent
import integration_tod3.RestActualLapseMassSmoothExhaustion

/-! The local Jacobi energy and the global physical divergence
agree in every genuine spatial chart. The weighted current is
always N grad_h N of the same lapse, with no independent energy. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function MeasureTheory Tod4 SpinClifford SwitchedFlux
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restMassActualAtlasLapseEnergy {M : Type*} [TopologicalSpace M]
    (A : ActualSpatialMetricAtlas M) (N Q : M→ℝ) (x : M) : ℝ :=
  fderiv ℝ (N ∘ (A.chart x).symm) (A.chart x x)
    (restMassActualAtlasLapseCurrent A N x (A.chart x x))/(N x)+(N x)^2*Q x

theorem rest_mass_actual_atlas_lapse_energy_reads_native
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M)
    (N Q : M→ℝ) (Ns : restActualSpatialWrittenSmooth A N)
    (p x : M) (hx : x∈(A.chart p).source) (Nx : 0<N x) :
    restMassActualAtlasLapseEnergy A N Q x=
      restMassNativeLapseEnergy (A.metric p) (N ∘ (A.chart p).symm) (Q ∘ (A.chart p).symm) (A.chart p x) := by
  let e := A.chart p
  let a := A.chart x
  let z := e x
  let t := a x
  let F := A.transition p x
  let u := N ∘ e.symm
  let v := N ∘ a.symm
  let Z := restMassActualAtlasLapseCurrent A N p z
  have zT := e.map_source hx
  have xS := A.memSource x
  have tT := a.map_source xS
  have o : F z=t := A.transition_reads hx
  have J : u=ᶠ[𝓝 z] v ∘ F := by
    filter_upwards [actual_spatialAtlas_local_written_overlap A p x x ⟨hx,xS⟩] with y hy
    change N (e.symm y)=N (a.symm (a (e.symm y)))
    rw [a.left_inv hy.2.2]
  have dv : DifferentiableAt ℝ v (F z) := by
    rw [o]
    exact (((Ns x) t tT).contDiffAt (a.open_target.mem_nhds tT)).differentiableAt (by simp)
  have D := (dv.hasFDerivAt.comp z (A.transitionDiff p x x ⟨hx,xS⟩).hasFDerivAt).fderiv
  rw [←J.fderiv_eq] at D
  have P := congrArg (fun T : SpaceModel→L[ℝ]ℝ=>T Z) D
  change (fderiv ℝ u z) Z=(fderiv ℝ v (F z)) ((fderiv ℝ F z) Z) at P
  have L := rest_mass_actual_atlas_lapse_current_same_physical_vector A N Ns p x x ⟨hx,xS⟩
  change (fderiv ℝ F z) Z=restMassActualAtlasLapseCurrent A N x t at L
  rw [o,L] at P
  have h : u z=N x := e.left_inv hx ▸ rfl
  have E : (fderiv ℝ u z) Z=(N x)*(∑ i : Ix3,normCutSpatialPartial u z i*
      restMassNativeGradient (A.metric p) u z i) := by
    have B := congrArg (fderiv ℝ u z) (sum_smul_endUnitAxis Z)
    simp only [map_sum,map_smul,smul_eq_mul] at B
    rw [←B,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (u z*restMassNativeGradient (A.metric p) u z i)*normCutSpatialPartial u z i=_
    rw [h]
    ring
  unfold restMassActualAtlasLapseEnergy restMassNativeLapseEnergy
  change (fderiv ℝ v t) (restMassActualAtlasLapseCurrent A N x t)/N x+(N x)^2*Q x=
    (∑ i : Ix3,normCutSpatialPartial u z i*restMassNativeGradient (A.metric p) u z i)+
      (u z)^2*Q (e.symm z)
  rw [←P,E,h,e.left_inv hx]
  field_simp [Nx.ne']

def restMassActualAtlasPhysicalLapseDivergence
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M)
    (N Q : M→ℝ) (Ns : restActualSpatialWrittenSmooth A N) (Qc : Continuous Q)
    (N0 : ∀ x,0<N x)
    (hSym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (jacobi : ∀ p y,y∈(A.chart p).target→
      restMassNativeLapseLaplacian (A.metric p) (N ∘ (A.chart p).symm) y=
        Q ((A.chart p).symm y)*N ((A.chart p).symm y)) :
    RestActualSpatialDivergenceField A := by
  let E := restMassActualAtlasLapseEnergy A N Q
  have hGrad (p : M) (i : Ix3) : ContDiffOn ℝ ∞
      (fun y=>restMassNativeGradient (A.metric p) (N ∘ (A.chart p).symm) y i) (A.chart p).target := by
    let e := A.chart p
    have d := (Ns p).fderiv_of_isOpen e.open_target (by simp : ∞+1≤∞)
    have Q (i j : Ix3) := actualMatrix_inverse_coefficient_contDiffOn e.target (A.metric p) (A.metricSmooth p)
      (fun y hy=>(A.metricPositive p y hy).ne') i j
    unfold restMassNativeGradient
    exact ContDiffOn.sum (fun j _=>(Q i j).mul (d.clm_apply contDiffOn_const))
  refine {
    vector := restMassActualAtlasLapseCurrent A N
    smooth := rest_mass_actual_atlas_lapse_current_smooth A N Ns
    changes := rest_mass_actual_atlas_lapse_current_same_physical_vector A N Ns
    divergence := E
    divContinuous := ?_
    actual_div := ?_ }
  · rw [continuous_iff_continuousAt]
    intro x
    let e := A.chart x
    let z := e x
    let v := N ∘ e.symm
    let q := Q ∘ e.symm
    let D := restMassNativeLapseEnergy (A.metric x) v q
    have xS := A.memSource x
    have zT := e.map_source xS
    have vD := (Ns x).fderiv_of_isOpen e.open_target (by simp : ∞+1≤∞)
    have Ec₁ : ContDiffOn ℝ ∞ (fun y=>∑ i : Ix3,normCutSpatialPartial v y i*
        restMassNativeGradient (A.metric x) v y i) e.target :=
      ContDiffOn.sum (fun i _=>(vD.clm_apply contDiffOn_const).mul (hGrad x i))
    have Ec : ContinuousOn D e.target := Ec₁.continuousOn.add
      (((Ns x).continuousOn.pow 2).mul (Qc.comp_continuousOn e.symm.continuousOn))
    have P := (Ec.continuousAt (e.open_target.mem_nhds zT)).comp
      (e.continuousOn.continuousAt (e.open_source.mem_nhds xS))
    apply P.congr
    filter_upwards [e.open_source.mem_nhds xS] with y hy
    exact (rest_mass_actual_atlas_lapse_energy_reads_native A N Q Ns x y hy (N0 y)).symm
  · intro p y hy
    let e := A.chart p
    let x := e.symm y
    let v := N ∘ e.symm
    let q := Q ∘ e.symm
    let h := A.metric p
    let ρ := actualHorizontalChartDensity h
    have A₁ : DifferentiableAt ℝ v y := (((Ns p) y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    have h₁ (i j : Ix3) : DifferentiableAt ℝ (fun z=>h z i j) y :=
      (((A.metricSmooth p i j) y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    have h₂ : ∀ᶠ z in 𝓝 y,(h z).transpose=h z :=
      (e.open_target.eventually_mem hy).mono (fun z hz=>hSym p z hz)
    have G₁ (i : Ix3) : DifferentiableAt ℝ (fun z=>restMassNativeGradient h v z i) y :=
      (((hGrad p i) y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    have P := rest_actual_original_lapse_energy_reads_actual_density_divergence h v q y
      (A.metricPositive p y hy) h₁ h₂ A₁ G₁ (jacobi p y hy)
    have H := rest_mass_actual_atlas_lapse_energy_reads_native A N Q Ns p x (e.map_target hy) (N0 x)
    have ey : e x=y := e.right_inv hy
    change E x=restMassNativeLapseEnergy h v q (e x) at H
    rw [ey] at H
    change _=ρ y*E x
    rw [H]
    exact P

#print axioms rest_mass_actual_atlas_lapse_energy_reads_native
#print axioms restMassActualAtlasPhysicalLapseDivergence
end
end EMClassification.Tod3.RestHarmonic
