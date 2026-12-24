import integration_tod3.RecoveryActualStaticNormalRicciSpatial

/-! The C30R branch C₀=0, d₀>0. The unchanged spatial
Einstein equation of the original static chart, with its
same actual electric two-form, forces the actual Hessian. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 25000000

private theorem recovery_static_cases_1 {V : Type*} (a : V) (f : Ix3→V) :
    Fin.cases a f (1:Ix4)=f 0 := rfl
private theorem recovery_static_cases_2 {V : Type*} (a : V) (f : Ix3→V) :
    Fin.cases a f (2:Ix4)=f 1 := rfl
private theorem recovery_static_cases_3 {V : Type*} (a : V) (f : Ix3→V) :
    Fin.cases a f (3:Ix4)=f 2 := rfl

def actualRecoveryStaticElectricSlots (n : ℝ) (e : Tangent) : Matrix Ix4 Ix4 ℝ :=
  fun i j=>Fin.cases (Fin.cases 0 (fun j=>n*e j) j)
    (fun i=>Fin.cases (-(n*e i)) (fun _=>0) j) i

theorem actual_recovery_static_same_electric_spatial_stress
    (h : SpatialCov2) (N : SpaceModel→ℝ) (F : Cov2) (z : SpaceTimeModel)
    (h1 : h (actualRecoveryProductSpace z)=1) (N0 : N (actualRecoveryProductSpace z)≠0)
    (e : Tangent) (ff : F z 0 0=0)
    (f0 : ∀ a : Ix3,F z 0 a.succ=N (actualRecoveryProductSpace z)*e a)
    (f1 : ∀ a : Ix3,F z a.succ 0= -(N (actualRecoveryProductSpace z)*e a))
    (f2 : ∀ a b : Ix3,F z a.succ b.succ=0) (i j : Ix3) :
    2*emStress (actualRecoveryStaticWritten (fun y=>N y^2) h) F z i.succ j.succ=
      sq3 e*(1:SpinRealMatrix) i j-2*e i*e j := by
  let x := actualRecoveryProductSpace z
  let n := N x
  let G := actualRecoveryStaticWritten (fun y=>N y^2) h
  have GN : G z=actualRecoveryStaticBlock (n^2) 1 := by
    change actualRecoveryStaticBlock _ (h x)=_
    rw [h1]
  have hInv : (1:SpinRealMatrix)⁻¹=1 := by
    simpa only [mul_one] using Matrix.nonsing_inv_mul (1:SpinRealMatrix) (by simp)
  have I : (G z)⁻¹=actualRecoveryStaticBlock ((n^2)⁻¹) 1 := by
    rw [GN,actual_recovery_static_block_inverse _ _ (pow_ne_zero _ N0) (by simp),hInv]
  have FI : F z=actualRecoveryStaticElectricSlots n e := by
    ext a b
    refine Fin.cases ?_ (fun a=>?_) a <;> refine Fin.cases ?_ (fun b=>?_) b
    · exact ff
    · exact f0 b
    · exact f1 a
    · exact f2 a b
  change 2*emStress G F z i.succ j.succ=_
  unfold emStress raiseTwo
  rw [I,GN,FI]
  fin_cases i <;> fin_cases j <;>
    norm_num [actualRecoveryStaticBlock,actualRecoveryStaticElectricSlots,Fin.sum_univ_succ,
      recovery_static_cases_1,recovery_static_cases_2,recovery_static_cases_3,sq3,dot3,Matrix.one_apply] <;>
    field_simp [show n≠0 from N0] <;> ring

theorem actual_recovery_same_static_Einstein_Maxwell_forces_same_Hessian_zero
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (p N u : SpaceModel→ℝ)
    (hs : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (ps : ContDiffOn ℝ ∞ p Ω) (ns : ContDiffOn ℝ ∞ N Ω) (us : ContDiffOn ℝ ∞ u Ω)
    (sy : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (Np : ∀ y∈Ω,0<N y) (z : SpaceTimeModel) (hz : actualRecoveryProductSpace z∈Ω)
    (h1 : h (actualRecoveryProductSpace z)=1)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) (actualRecoveryProductSpace z) d=0)
    (d₀ : ℝ) (posd : 0<d₀) (posp : 0<p (actualRecoveryProductSpace z))
    (scale : p (actualRecoveryProductSpace z)^2-N (actualRecoveryProductSpace z)^2=d₀^2)
    (flat : ∀ i j,actualNativeOriginalRiemannMatrix (actualRecoveryMetric h u) i j
      (actualRecoveryProductSpace z)=0)
    (harmonic : actualRecoveryDensityLaplace h u (actualRecoveryProductSpace z)=0)
    (dn : ∀ᶠ y in 𝓝 (actualRecoveryProductSpace z),∀ j,
      actualRecoveryLogDifferentialAxis N y j=p y*actualRecoveryLogDifferentialAxis u y j)
    (dp : ∀ j,actualRecoveryLogDifferentialAxis p (actualRecoveryProductSpace z) j=
      N (actualRecoveryProductSpace z)*actualRecoveryLogDifferentialAxis u (actualRecoveryProductSpace z) j)
    (F : Cov2) (ff : F z 0 0=0)
    (f0 : ∀ a : Ix3,F z 0 a.succ=N (actualRecoveryProductSpace z)*
      actualRecoveryLogDifferentialAxis u (actualRecoveryProductSpace z) a)
    (f1 : ∀ a : Ix3,F z a.succ 0= -(N (actualRecoveryProductSpace z)*
      actualRecoveryLogDifferentialAxis u (actualRecoveryProductSpace z) a))
    (f2 : ∀ a b : Ix3,F z a.succ b.succ=0)
    (Ein : ∀ i j,ricci (actualRecoveryStaticWritten (fun y=>N y^2) h) z i j=
        2*emStress (actualRecoveryStaticWritten (fun y=>N y^2) h) F z i j) :
    actualRecoveryCovariantHessian h u (actualRecoveryProductSpace z)=0 := by
  let x := actualRecoveryProductSpace z
  let E := actualRecoveryLogDifferentialAxis u x
  let P := actualRecoveryCovariantHessian h u x
  have Np' := Np x hz
  have pd : DifferentiableAt ℝ p x := (ps.contDiffAt (O.mem_nhds hz)).differentiableAt (by simp)
  have ud : ContDiffAt ℝ 2 u x := (us.contDiffAt (O.mem_nhds hz)).of_le (by simp)
  have PÅ : P=actualRecoveryHessianAxes u x :=
    actual_original_covariant_hessian_same_normal h u x h0
  have hne := actual_same_lapse_Hessian_from_log_potential_on_normal_chart h p N u x h0 pd ud dn dp
  have rs (i j : Ix3) : lineRicci P E i j=spatialNativeRicci h x i j := by
    rw [actual_native_ricci_normal_same_flat_and_Maxwell Ω O h u hs us sy po x hz h1 h0 flat harmonic i j]
    change P i j-E i*E j+(if i=j then sq3 E else 0)=
      actualRecoveryHessianAxes u x i j-E i*E j+sq3 E*h x i j
    rw [PÅ,h1,Matrix.one_apply]
    split <;> ring
  have ev (i j : Ix3) : lineRicci P E i j-actualRecoveryCovariantHessian h N x i j/N x=
      (if i=j then sq3 E else 0)-2*E i*E j := by
    rw [rs,←actual_recovery_same_static_spatial_Ricci_at_written_normal_chart Ω O h N hs ns sy po Np z hz h0 i j,
      Ein,actual_recovery_static_same_electric_spatial_stress h N F z h1 Np'.ne' E ff f0 f1 f2 i j,
      Matrix.one_apply]
    split <;> ring
  exact static_source_Hessian_zero P (actualRecoveryCovariantHessian h N x) E (p x) (N x) d₀
    posp Np' posd scale hne ev

#print axioms actual_recovery_static_same_electric_spatial_stress
#print axioms actual_recovery_same_static_Einstein_Maxwell_forces_same_Hessian_zero
end
end EMClassification.Tod3.Recovery