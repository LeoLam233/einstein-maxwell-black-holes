import TOD2_REALIZATION_KN_S0_TRUE_ACTUAL_MAXWELL_REGISTERED_READ_R12
import TOD2_REALIZATION_KN_S0_ACTUAL_COROTATING_EINSTEIN_R8

/-! The true metric and two original field readbacks are assembled
on exactly the prescribed regular s=0 branch. In particular the
Einstein residual vanishes for the actual registered fields. -/
namespace EMClassification.KNConverse
open Set Filter Function Tod4
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_original_metric_open_eqOn_reads_same_Ricci
    (g G:Cov2) (O:Set SpaceTimeModel) (Oo:IsOpen O) (loc:EqOn g G O)
    (x:SpaceTimeModel) (hx:x∈O) (i j:Ix4) :
    ricci g x i j=ricci G x i j := by
  have E (d a b:Ix4) (y:SpaceTimeModel) (hy:y∈O) :
      chartPartial (fun z=>g z a b) y d=chartPartial (fun z=>G z a b) y d := by
    have c : (fun z=>g z a b)=ᶠ[𝓝 y] (fun z=>G z a b) :=
      (show ∀ᶠ z in 𝓝 y,z∈O from Oo.mem_nhds hy).mono (fun z hz=>congrArg (fun T:FourMatrix=>T a b) (loc hz))
    unfold chartPartial
    rw [c.fderiv_eq]
  have Γ (a b c:Ix4) (y:SpaceTimeModel) (hy:y∈O) :
      christoffel g y a b c=christoffel G y a b c := by
    unfold christoffel
    simp only [loc hy,E _ _ _ y hy]
  have D (d a b c:Ix4) :
      chartPartial (fun z=>christoffel g z a b c) x d=
        chartPartial (fun z=>christoffel G z a b c) x d := by
    have C : (fun z=>christoffel g z a b c)=ᶠ[𝓝 x] (fun z=>christoffel G z a b c) :=
      (show ∀ᶠ z in 𝓝 x,z∈O from Oo.mem_nhds hx).mono (Γ a b c)
    unfold chartPartial
    rw [C.fderiv_eq]
  simp only [ricci,D,Γ _ _ _ x hx]

theorem kn_sZero_actual_prescribed_rotation_seed_is_Einstein
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P))
    (i j:Ix4) :
    let t := Real.pi/2
    let U := originalU (actualKNWrittenErnst P)
    let w := fun _ : ℝ=>knSeedOriginalPrimitive P.spin
    let g := registeredAngleMetric (actualKNWrittenMetric P) U w t
    let P1 := registeredAngleFirst U (actualKNWrittenPhi P) (actualKNWrittenEM P)
      (actualKNWrittenCorrected P) w t
    let P2 := registeredAngleSecond U (actualKNWrittenCorrected P) w t
    ricci g y i j=2*(emStress g (readRealTwo P1) y i j+emStress g (readRealTwo P2) y i j) := by
  let O := actualKNPositiveOrientationBox (outer P)
  let t := Real.pi/2
  let U := originalU (actualKNWrittenErnst P)
  let w := fun _ : ℝ=>knSeedOriginalPrimitive P.spin
  let g := registeredAngleMetric (actualKNWrittenMetric P) U w t
  let P1 := registeredAngleFirst U (actualKNWrittenPhi P) (actualKNWrittenEM P)
    (actualKNWrittenCorrected P) w t
  let P2 := registeredAngleSecond U (actualKNWrittenCorrected P) w t
  let p := knSeedActualCorotatingChart P.spin
  let G := actualCoordinatePull p (seedPhysicalProductField (radialDelta P) seedPhysicalSpinIndependentSphere)
  let F := actualCoordinatePull p (fun _=>actualKNSeedElectricTwo)
  have h : EqOn g G O := fun x hx=>kn_sZero_true_registered_metric_is_physical_corotating_pull P x hx
  have E := kn_original_metric_open_eqOn_reads_same_Ricci g G O
    (kn_off_axis_actual_box_open_and_convex (outer P)).1 h y hy i j
  have R := kn_sZero_actual_product_pull_solves_Einstein P y hy i j
  obtain ⟨A,B⟩ := kn_sZero_actual_registered_two_real_fields P y hy
  change readRealTwo P1 y=0 at A
  change readRealTwo P2 y=F y at B
  change ricci g y i j=2*(emStress g (readRealTwo P1) y i j+emStress g (readRealTwo P2) y i j)
  rw [E,R]
  simp only [←emStressPointMatrix_is_actual,h hy,A,B]
  have Z : emStressPointMatrix (G y) 0 i j=0 := by simp [emStressPointMatrix,emStressRaisedScalar,matrixFrobeniusRead]
  rw [Z,zero_add]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_original_metric_open_eqOn_reads_same_Ricci
#print axioms EMClassification.KNConverse.kn_sZero_actual_prescribed_rotation_seed_is_Einstein
