import integration_tod3.StationaryActualCoordinateEM
/-! Written physical equations depend only on the same open tensor germs. -/
namespace EMClassification
open Set Filter
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem norm_actual_chartPartial_congr_open_eqOn
    (O:Set SpaceTimeModel) (o:IsOpen O) (f g:SpaceTimeModel→ℝ) (E:EqOn f g O)
    (x:SpaceTimeModel) (X:x∈O) (i:Ix4) : chartPartial f x i=chartPartial g x i := by
  have F : f=ᶠ[𝓝 x] g := (show ∀ᶠ y in 𝓝 x,y∈O from o.mem_nhds X).mono E
  unfold chartPartial
  rw [F.fderiv_eq]

theorem norm_actual_christoffel_congr_open_same_metric
    (O:Set SpaceTimeModel) (o:IsOpen O) (g h:Cov2) (E:EqOn g h O)
    (x:SpaceTimeModel) (X:x∈O) (a i j:Ix4) :
    christoffel g x a i j=christoffel h x a i j := by
  have P (i j k:Ix4) : chartPartial (fun y=>g y j k) x i=chartPartial (fun y=>h y j k) x i :=
    norm_actual_chartPartial_congr_open_eqOn O o _ _ (fun y Y=>congrArg (fun C:Matrix Ix4 Ix4 ℝ=>C j k) (E Y)) x X i
  simp only [christoffel,E X,P]

theorem norm_actual_Ricci_congr_open_same_metric
    (O:Set SpaceTimeModel) (o:IsOpen O) (g h:Cov2) (E:EqOn g h O)
    (x:SpaceTimeModel) (X:x∈O) (i j:Ix4) : ricci g x i j=ricci h x i j := by
  have C (a b c:Ix4) : EqOn (fun y=>christoffel g y a b c) (fun y=>christoffel h y a b c) O :=
    fun y Y=>norm_actual_christoffel_congr_open_same_metric O o g h E y Y a b c
  have D (a b c l:Ix4) : chartPartial (fun y=>christoffel g y a b c) x l=
      chartPartial (fun y=>christoffel h y a b c) x l :=
    norm_actual_chartPartial_congr_open_eqOn O o _ _ (C a b c) x X l
  have Cx (a b c:Ix4) : christoffel g x a b c=christoffel h x a b c := C a b c X
  simp only [ricci,D,Cx]

theorem norm_actual_exteriorDerivative_congr_open_same_two
    (O:Set SpaceTimeModel) (o:IsOpen O) (F B:Cov2) (E:EqOn F B O)
    (x:SpaceTimeModel) (X:x∈O) (i j k:Ix4) :
    exteriorDerivative F x i j k=exteriorDerivative B x i j k := by
  have P (i j k:Ix4) : chartPartial (fun y=>F y j k) x i=chartPartial (fun y=>B y j k) x i :=
    norm_actual_chartPartial_congr_open_eqOn O o _ _ (fun y Y=>congrArg (fun C:Matrix Ix4 Ix4 ℝ=>C j k) (E Y)) x X i
  simp only [exteriorDerivative,P]

theorem norm_actual_EinsteinMaxwellAt_congr_same_open_tensor_germs
    (O:Set SpaceTimeModel) (o:IsOpen O) (g F h B:Cov2) (G:EqOn g h O) (A:EqOn F B O)
    (x:SpaceTimeModel) (X:x∈O) :
    EinsteinMaxwellAt g F x ↔ EinsteinMaxwellAt h B x := by
  have R := norm_actual_Ricci_congr_open_same_metric O o g h G x X
  have S (i j:Ix4) : emStress g F x i j=emStress h B x i j := by
    simp only [emStress,raiseTwo,G X,A X]
  have C := norm_actual_exteriorDerivative_congr_open_same_two O o F B A x X
  have HA : EqOn (hodgeTwo g F) (hodgeTwo h B) O := by
    intro y Y
    ext a b
    simp only [hodgeTwo,raiseTwo,G Y,A Y]
  have D := norm_actual_exteriorDerivative_congr_open_same_two O o _ _ HA x X
  simp only [EinsteinMaxwellAt,R,S,C,D]

end
end EMClassification
#print axioms EMClassification.norm_actual_Ricci_congr_open_same_metric
#print axioms EMClassification.norm_actual_EinsteinMaxwellAt_congr_same_open_tensor_germs

