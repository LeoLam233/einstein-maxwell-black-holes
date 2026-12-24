import integration_tod3.RecoveryActualNormalConformalRicciFromSameFlat

/-! C30R reduction d(X(u))=0 from the same Maxwell b
and true Killing X. This computes Cartan's identity in a
real normal chart, including the derivative of the oriented
density and the raise of the original electric covector. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000

def actualRecoveryCurlAxisJet (D : SpinRealMatrix) : Tangent :=
  ![D 1 2-D 2 1,D 2 0-D 0 2,D 0 1-D 1 0]

theorem actual_axial_Maxwell_Cartan_curl_algebra
    (H D : SpinRealMatrix) (E X : Tangent)
    (hs : ∀ i j,H i j=H j i) (ht : ∑ i : Ix3,H i i=0)
    (ds : ∀ i j,D i j+D j i=0) (k : Ix3) :
    actualRecoveryCurlAxisJet (fun i j=>(cross3 (H i) X+cross3 E (D i)) j) k=
      dot3 (H k) X+dot3 E (D k) := by
  have h20 : H 2 0=H 0 2 := hs 2 0
  have h21 : H 2 1=H 1 2 := hs 2 1
  have h10 : H 1 0=H 0 1 := hs 1 0
  have T : H 2 2= -H 0 0-H 1 1 := by rw [Fin.sum_univ_three] at ht; linarith only [ht]
  have d0 : D 0 0=0 := by linarith only [ds 0 0]
  have d1 : D 1 1=0 := by linarith only [ds 1 1]
  have d2 : D 2 2=0 := by linarith only [ds 2 2]
  have d10 : D 1 0= -D 0 1 := by linarith only [ds 1 0]
  have d20 : D 2 0= -D 0 2 := by linarith only [ds 2 0]
  have d21 : D 2 1= -D 1 2 := by linarith only [ds 2 1]
  fin_cases k <;> simp [actualRecoveryCurlAxisJet,cross3,dot3,h20,h21,h10,T,d0,d1,d2,d10,d20,d21] <;> ring

theorem actual_native_normal_density_value_and_jet
    (h : SpatialCov2) (x : SpaceModel) (h1 : h x=1)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) x d=0)
    (H : ∀ a b,DifferentiableAt ℝ (fun y=>h y a b) x) (k : Ix3) :
    actualHorizontalChartDensity h x=1 ∧
    DifferentiableAt ℝ (actualHorizontalChartDensity h) x ∧
    normCutSpatialPartial (actualHorizontalChartDensity h) x k=0 := by
  have p : 0<(h x).det := by simp [h1]
  have d := actualHorizontal_density_chart_partial h x k p H
  have E : actualHorizontalRaisedMetricDirectional h x k=0 := by
    unfold actualHorizontalRaisedMetricDirectional
    rw [show (fun a b=>normCutSpatialPartial (fun y=>h y a b) x k)=(0:SpinRealMatrix)
        from by ext a b; exact h0 k a b,mul_zero]
  refine ⟨by simp [actualHorizontalChartDensity,h1],d.1,?_⟩
  rw [d.2]
  simp only [E,Matrix.zero_apply,Finset.sum_const_zero,mul_zero]

theorem actual_recovery_native_directional_partial_sub
    (f g : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (F : DifferentiableAt ℝ f x) (G : DifferentiableAt ℝ g x) :
    normCutSpatialPartial (fun y=>f y-g y) x i=
      normCutSpatialPartial f x i-normCutSpatialPartial g x i := by
  have E := (F.hasFDerivAt.sub G.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>f y-g y) x=fderiv ℝ f x-fderiv ℝ g x at E
  exact congrArg (fun D : SpaceModel→L[ℝ]ℝ=>D (endUnitAxis i)) E

theorem actual_recovery_cross_coord_derivative
    (V X : SpaceModel→Tangent) (x : SpaceModel) (d k : Ix3)
    (vd : ∀ a,DifferentiableAt ℝ (fun y=>V y a) x)
    (xd : ∀ a,DifferentiableAt ℝ (fun y=>X y a) x) :
    let Vd := fun a=>normCutSpatialPartial (fun y=>V y a) x d
    let Xd := fun a=>normCutSpatialPartial (fun y=>X y a) x d
    normCutSpatialPartial (fun y=>cross3 (V y) (X y) k) x d=
      cross3 Vd (X x) k+cross3 (V x) Xd k := by
  intro A B
  have F (i j k l : Ix3) : normCutSpatialPartial
      (fun y=>V y i*X y j-V y k*X y l) x d=
      (A i*X x j+V x i*B j)-(A k*X x l+V x k*B l) := by
    rw [actual_recovery_native_directional_partial_sub (fun y=>V y i*X y j)
      (fun y=>V y k*X y l) x d ((vd i).mul (xd j)) ((vd k).mul (xd l))]
    rw [actual_written_partial_mul (fun y=>V y i) (fun y=>X y j) x d (vd i) (xd j),
      actual_written_partial_mul (fun y=>V y k) (fun y=>X y l) x d (vd k) (xd l)]
  fin_cases k
  · change normCutSpatialPartial (fun y=>V y 1*X y 2-V y 2*X y 1) x d=_
    rw [F]
    change _=(A 1*X x 2-A 2*X x 1)+(V x 1*B 2-V x 2*B 1)
    ring
  · change normCutSpatialPartial (fun y=>V y 2*X y 0-V y 0*X y 2) x d=_
    rw [F]
    change _=(A 2*X x 0-A 0*X x 2)+(V x 2*B 0-V x 0*B 2)
    ring
  · change normCutSpatialPartial (fun y=>V y 0*X y 1-V y 1*X y 0) x d=_
    rw [F]
    change _=(A 0*X x 1-A 1*X x 0)+(V x 0*B 1-V x 1*B 0)
    ring

def actualRecoveryAxialElectricRead (u : SpaceModel→ℝ) (X : SpaceModel→Tangent)
    (x : SpaceModel) : ℝ :=
  dot3 (actualRecoveryLogDifferentialAxis u x) (X x)

theorem actual_recovery_Maxwell_Cartan_true_normal_axial_electric_constant_first_jet
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (u b : SpaceModel→ℝ) (X : SpaceModel→Tangent) (σ : ℝ) (σ0 : σ≠0)
    (H : ∀ a c,ContDiffOn ℝ ∞ (fun y=>h y a c) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (S : ∀ y∈Ω,∀ a c,h y a c=h y c a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) (h1 : h x=1)
    (h0 : ∀ d a c,normCutSpatialPartial (fun y=>h y a c) x d=0)
    (bd : ContDiffAt ℝ 2 b x) (xd : ∀ a,DifferentiableAt ℝ (fun y=>X y a) x)
    (kill : ∀ i j,normCutSpatialPartial (fun y=>X y j) x i+
      normCutSpatialPartial (fun y=>X y i) x j=0)
    (harm : actualRecoveryDensityLaplace h u x=0)
    (db : actualRecoveryLogDifferentialAxis b=ᶠ[𝓝 x](fun y=>
      (σ*actualHorizontalChartDensity h y) • cross3 (actualRecoveryGradient h u y) (X y)))
    (d : Ix3) :
    normCutSpatialPartial (actualRecoveryAxialElectricRead u X) x d=0 := by
  let E := actualRecoveryLogDifferentialAxis u x
  let A := actualRecoveryHessianAxes u x
  let D : SpinRealMatrix := fun i j=>normCutSpatialPartial (fun y=>X y j) x i
  let V := actualRecoveryGradient h u
  let ρ := actualHorizontalChartDensity h
  have Hd (i j : Ix3) : DifferentiableAt ℝ (fun y=>h y i j) x :=
    ((H i j).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have hd (i : Ix3) := actual_native_normal_density_value_and_jet h x h1 h0 Hd i
  have ud : ContDiffAt ℝ 2 u x := (U.contDiffAt (O.mem_nhds hx)).of_le (by simp)
  have vd (a : Ix3) : DifferentiableAt ℝ (fun y=>V y a) x := by
    change DifferentiableAt ℝ (fun y=>∑ j,((h y)⁻¹) a j*normCutSpatialPartial u y j) x
    exact (HasFDerivAt.fun_sum (u:=(Finset.univ : Finset Ix3)) (fun j _=>
      (((actual_native_spin_inverse_h_smooth Ω h H S P a j).contDiffAt
        (O.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.mul
        (actual_normCutSpatialPartial_of_C2 u x ud j).hasFDerivAt)).differentiableAt
  have v0 : V x=E := by
    have I : (1:SpinRealMatrix)⁻¹=1 := by
      simpa only [mul_one] using Matrix.nonsing_inv_mul (1:SpinRealMatrix) (by simp)
    change ((h x)⁻¹).mulVec E=E
    rw [h1,I,Matrix.one_mulVec]
  have v1 (i a : Ix3) : normCutSpatialPartial (fun y=>V y a) x i=A i a :=
    actual_original_h_raised_gradient_normal_first_jet Ω O h u H U S P x hx h1 h0 i a
  have tr : ∑ i : Ix3,A i i=0 :=
    (actual_native_density_Laplace_reads_same_normal_hessian_trace Ω O h u H U S P x hx h1 h0).symm.trans harm
  have Cs (k : Ix3) : DifferentiableAt ℝ (fun y=>cross3 (V y) (X y) k) x := by
    fin_cases k
    · exact ((vd 1).mul (xd 2)).sub ((vd 2).mul (xd 1))
    · exact ((vd 2).mul (xd 0)).sub ((vd 0).mul (xd 2))
    · exact ((vd 0).mul (xd 1)).sub ((vd 1).mul (xd 0))
  have bj (i j : Ix3) : actualRecoveryHessianAxes b x i j=
      σ*(cross3 (A i) (X x)+cross3 E (D i)) j := by
    have e : (fun y=>actualRecoveryLogDifferentialAxis b y j)=ᶠ[𝓝 x]
        (fun y=>(σ*ρ y)*cross3 (V y) (X y) j) :=
      db.mono fun y hy=>congrFun hy j
    have R := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) e.fderiv_eq
    change actualRecoveryHessianAxes b x i j=
      normCutSpatialPartial (fun y=>(σ*ρ y)*cross3 (V y) (X y) j) x i at R
    rw [R,actual_written_partial_mul _ _ x i ((hd i).2.1.const_mul σ) (Cs j)]
    have dr : normCutSpatialPartial (fun y=>σ*ρ y) x i=0 := by
      rw [actual_written_partial_mul (fun _=>σ) ρ x i (differentiableAt_const σ) (hd i).2.1,
        (hd i).2.2]
      simp [normCutSpatialPartial]
    have CE := actual_recovery_cross_coord_derivative V X x i j vd xd
    dsimp only at CE
    simp_rw [v1] at CE
    change normCutSpatialPartial (fun y=>cross3 (V y) (X y) j) x i=
      cross3 (A i) (X x) j+cross3 (V x) (D i) j at CE
    rw [dr,(hd i).1,zero_mul,zero_add,mul_one,CE,v0]
    rfl
  have sb (i j : Ix3) : actualRecoveryHessianAxes b x i j=actualRecoveryHessianAxes b x j i :=
    actual_scalarChartPartial_second_symm b x bd i j
  let B : SpinRealMatrix := fun i j=>(cross3 (A i) (X x)+cross3 E (D i)) j
  have Bsym (i j : Ix3) : B i j=B j i := by
    have E' : σ*B i j=σ*B j i := (bj i j).symm.trans ((sb i j).trans (bj j i))
    exact mul_left_cancel₀ σ0 E'
  have bz : actualRecoveryCurlAxisJet B d=0 := by
    fin_cases d
    · exact sub_eq_zero.mpr (Bsym 1 2)
    · exact sub_eq_zero.mpr (Bsym 2 0)
    · exact sub_eq_zero.mpr (Bsym 0 1)
  have N := actual_axial_Maxwell_Cartan_curl_algebra A D E (X x)
    (fun i j=>actual_scalarChartPartial_second_symm u x ud i j) tr kill d
  change actualRecoveryCurlAxisJet B d=_ at N
  rw [bz] at N
  let e (j : Ix3) := fun y=>actualRecoveryLogDifferentialAxis u y j
  let f (j : Ix3) := fun y=>e j y*X y j
  have fe (j : Ix3) : DifferentiableAt ℝ (f j) x :=
    (actual_normCutSpatialPartial_of_C2 u x ud j).mul (xd j)
  have p (j : Ix3) : normCutSpatialPartial (f j) x d=A d j*X x j+E j*D d j :=
    actual_written_partial_mul (e j) (fun y=>X y j) x d
      (actual_normCutSpatialPartial_of_C2 u x ud j) (xd j)
  change normCutSpatialPartial (fun y=>f 0 y+f 1 y+f 2 y) x d=0
  have R := actual_written_partial_add (fun y=>f 0 y+f 1 y) (f 2) x d ((fe 0).add (fe 1)) (fe 2)
  rw [R,actual_written_partial_add (f 0) (f 1) x d (fe 0) (fe 1),p,p,p]
  unfold dot3 at N
  linarith only [N]

#print axioms actual_axial_Maxwell_Cartan_curl_algebra
#print axioms actual_native_normal_density_value_and_jet
#print axioms actual_recovery_cross_coord_derivative
#print axioms actual_recovery_Maxwell_Cartan_true_normal_axial_electric_constant_first_jet
end
end EMClassification.Tod3.Recovery