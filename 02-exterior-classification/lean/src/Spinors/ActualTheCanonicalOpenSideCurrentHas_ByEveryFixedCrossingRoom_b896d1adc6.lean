import integration_tod3.SpinActualTheOriginalDiagonalOfOnePhysicalMaxwellBookDeterminesBothCanonicalCurrentsIndependentlyOfFaceRepresentativeChoices

/-! The canonical current diagonal is exported explicitly, so the
actual crossing rooms receive it from the original open side and
do not request an independent current registration per test. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7800000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_native_each_actual_paired_written_current_reads_the_exact_same_original_two_slot_scalar_combination
    (v w t : M→ℝ) (vs : restActualSpatialWrittenSmooth A v)
    (ws : restActualSpatialWrittenSmooth A w) (ts : restActualSpatialWrittenSmooth A t)
    (E Z : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
        ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (x : M) :
    let W := actualPairedWrittenPhysicalSwitch v w t vs ws ts E Z sym tr
    let y := A.chart x x
    let a := v x^2+w x^2
    let m := max (v x^2-w x^2) (t x*a)
    ∀ i,actualNativeSwitchVector (W.left x) (W.right x) (W.E x) (W.J x) y i=
      (2*m)*(E.vector x y i)-a*(Z.vector x y i) := by
  intro W y a m i
  have xy : (A.chart x).symm y=x := (A.chart x).left_inv (A.memSource x)
  have L : W.left x y=v x^2-w x^2 := by
    change v ((A.chart x).symm y)^2-w ((A.chart x).symm y)^2=_
    rw [xy]
  have R : W.right x y=t x*(v x^2+w x^2) := by
    change t ((A.chart x).symm y)*(v ((A.chart x).symm y)^2+w ((A.chart x).symm y)^2)=_
    rw [xy]
  have P : W.J x y i=-(v x^2+w x^2)*(Z.vector x y i) := by
    change -(v ((A.chart x).symm y)^2+w ((A.chart x).symm y)^2)*(Z.vector x y i)=_
    rw [xy]
  have Q : W.E x y i=2*(E.vector x y i) := rfl
  simp only [actualNativeSwitchVector,Pi.add_apply,Pi.smul_apply,smul_eq_mul,L,R,P,Q]
  dsimp only [m,a]
  ring

theorem actual_native_the_true_open_half_canonical_diagonal_current_gives_the_crossing_read_for_each_order_with_no_extra_registration
    (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (ρ : M→M) (f t : M→ℝ) (faceE faceZ : M→SpaceModel)
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)) :
    let C := A.restrictOpen U Uo
    let u := fun (k : Bool) (x : U)=>if k then f (ρ x.val) else f x.val
    let w := fun (k : Bool) (x : U)=>if k then f x.val else f (ρ x.val)
    let v := fun x : U=>t x.val
    let e := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E faceE
    let z := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z faceZ
    ∀ (vs : ∀ k,restActualSpatialWrittenSmooth C (u k))
      (ws : ∀ k,restActualSpatialWrittenSmooth C (w k))
      (ts : restActualSpatialWrittenSmooth C v)
      (sym : ∀ p y,y∈(C.chart p).target→(C.metric p y).transpose=C.metric p y)
      (tr : ∀ p q x,x∈(C.chart p).source∩(C.chart q).source→
        ContDiffAt ℝ 2 (C.transition p q) (C.chart p x)),
    let W := fun k=>actualPairedWrittenPhysicalSwitch (u k) (w k) v (vs k) (ws k) ts E Z sym tr
    ∀ k (x : U),
      (fun i=>actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k f t e z x.val i)=
        actualNativeSwitchVector ((W k).left x) ((W k).right x) ((W k).E x) ((W k).J x) (C.chart x x) := by
  classical
  intro C u w v e z vs ws ts sym tr W k x
  funext i
  let y := C.chart x x
  let a := u k x^2+w k x^2
  let m := max (u k x^2-w k x^2) (v x*a)
  have R := actual_native_each_actual_paired_written_current_reads_the_exact_same_original_two_slot_scalar_combination
    (u k) (w k) v (vs k) (ws k) ts E Z sym tr x i
  change actualNativeSwitchVector ((W k).left x) ((W k).right x) ((W k).E x) ((W k).J x) y i=
    (2*m)*(E.vector x y i)-a*(Z.vector x y i) at R
  rw [R,actualSpinPhysicalOriginalHalfSwitchedCurrent,ite_eq_left x.property]
  change restActualSpatialAxisRead i ((2*m) • e x.val-a • z x.val)=_
  have eR : e x.val=E.vector x y :=
    actual_spin_the_ambient_point_function_reads_the_actual_original_Maxwell_vector_on_its_own_native_frame_diagonal U Uo E faceE x
  have zR : z x.val=Z.vector x y :=
    actual_spin_the_ambient_point_function_reads_the_actual_original_Maxwell_vector_on_its_own_native_frame_diagonal U Uo Z faceZ x
  rw [eR,zR]
  have er : restActualSpatialAxisRead i (E.vector x y)=(E.vector x y) i := rfl
  have zr : restActualSpatialAxisRead i (Z.vector x y)=(Z.vector x y) i := rfl
  simp only [map_sub,map_smul,smul_eq_mul,er,zr]

#print axioms actual_native_the_true_open_half_canonical_diagonal_current_gives_the_crossing_read_for_each_order_with_no_extra_registration
end
end EMClassification.Tod3.SpinEnd

