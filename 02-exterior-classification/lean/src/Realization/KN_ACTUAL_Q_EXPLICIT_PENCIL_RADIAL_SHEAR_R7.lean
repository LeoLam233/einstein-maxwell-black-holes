import TOD2_REALIZATION_KN_ACTUAL_Q_EXPLICIT_DYONIC_PENCIL_R5

/-! The exact real ζ/ξ pencil is unchanged across the actual overlap
between the two root charts and the Boyer–Lindquist chart. No
formal postulate about its signed collar extension is needed. -/
namespace EMClassification.KNConverse
open Set EMClassification.Tod3.ChartCovariance
open scoped BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_actual_real_q_wedge_under_same_turning_columns
    (u v:Ix4→ℝ) (J:Matrix Ix4 Ix4 ℝ) (i j:Ix4) :
    (J.transpose*Matrix.of (knActualQWedge u v)*J) i j=
      knActualQWedge (fun k=>∑ l,u l*J l k) (fun k=>∑l,v l*J l k) i j := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,knActualQWedge]
  ring

theorem kn_actual_signed_Q_radial_shear_reads_all_exact_prefactors
    (P:Parameters) (ε:ℝ) (x:SpaceTimeModel) (hr:outer P<axisRead 1 x) :
    let r:=axisRead 1 x
    let q:=axisRead 2 x
    let Δ:=radialDelta P r
    let S:=sigma P r (1-q^2)
    let J:=actualChartJacobian (originalKNSignedToBL P ε) x
    let B:=fun (u:Ix4→ℝ) j=>∑i,u i*J i j
    B (knActualQOne 1)=knActualQOne 1∧B (knActualQOne 2)=knActualQOne 2∧
    B (knActualQEta P.spin q)=(fun i=>knActualQEta P.spin q i-(ε*S/Δ)*knActualQOne 1 i)∧
    B (knActualQXi r P.spin)=knActualQXi r P.spin := by
  intro r q Δ S J B
  have JQ (i j:Ix4) : J i j=(if i=j then 1 else 0)-
      (if i=0∧j=1 then ε*(radialA P r/Δ) else 0)-
      (if i=3∧j=1 then ε*(P.spin/Δ) else 0) :=
    kn_actual_signed_to_BL_chart_jacobian P ε x hr i j
  have r1 (i:Ix4) : J 1 i=knActualQOne 1 i := by
    simp [JQ,knActualQOne]
  have q1 (i:Ix4) : J 2 i=knActualQOne 2 i := by
    simp [JQ,knActualQOne]
  have R (i:Ix4) : B (knActualQOne 1) i=knActualQOne 1 i := by
    simp [B,Fin.sum_univ_four,knActualQOne,r1]
  have Q (i:Ix4) : B (knActualQOne 2) i=knActualQOne 2 i := by
    simp [B,Fin.sum_univ_four,knActualQOne,q1]
  refine ⟨funext R,funext Q,funext fun i=>?_,funext fun i=>?_⟩
  · fin_cases i <;>
      simp [B,JQ,Fin.sum_univ_four,knActualQEta,knActualQOne,
        S,sigma,div_eq_mul_inv]
    all_goals ring
  · fin_cases i <;>
      simp [B,JQ,Fin.sum_univ_four,knActualQXi,knActualQOne,
        radialA,div_eq_mul_inv]
    all_goals ring

theorem kn_actual_signed_Q_radial_shear_preserves_true_expressed_dyonic_tensor
    (P:Parameters) (ε Qe Qm:ℝ) (x:SpaceTimeModel) (hr:outer P<axisRead 1 x) :
    actualCoordinatePull (originalKNSignedToBL P ε) (knActualExplicitQFaraday P.spin Qe Qm) x=
      knActualExplicitQFaraday P.spin Qe Qm x := by
  let y:=originalKNSignedToBL P ε x
  let r:=axisRead 1 x
  let q:=axisRead 2 x
  let J:=actualChartJacobian (originalKNSignedToBL P ε) x
  let S:=knNativeSigma P.spin r (-q)
  let α:=(r^2-P.spin^2*q^2)/S^2
  let β:=(2*P.spin*r*(-q))/S^2
  let Z:=Matrix.of (knActualQWedge (knActualQOne 1) (knActualQEta P.spin q))
  let X:=Matrix.of (knActualQWedge (knActualQOne 2) (knActualQXi r P.spin))
  let s:=Qe*α-Qm*β
  let t:=Qe*β+Qm*α
  have A (w:SpaceTimeModel) (R:axisRead 1 w=r) (Q:axisRead 2 w=q) :
      knActualExplicitQFaraday P.spin Qe Qm w=s • Z+t • X := by
    ext i j
    simp [knActualExplicitQFaraday,R,Q,s,t,Z,X,α,β,S,smul_eq_mul,div_eq_mul_inv]
    ring
  have Y := kn_actual_signed_to_BL_preserves_r_and_q P ε x
  have ⟨RR,QQ,C,V⟩:=kn_actual_signed_Q_radial_shear_reads_all_exact_prefactors P ε x hr
  have JZ : J.transpose*Z*J=Z := by
    ext i j
    rw [show Z=Matrix.of (knActualQWedge (knActualQOne 1) (knActualQEta P.spin q)) from rfl,
      kn_actual_real_q_wedge_under_same_turning_columns]
    let B:=fun (u:Ix4→ℝ) j=>∑l:Ix4,u l*J l j
    change knActualQWedge (B (knActualQOne 1)) (B (knActualQEta P.spin q)) i j=_
    have R : B (knActualQOne 1)=knActualQOne 1 := RR
    have T : B (knActualQEta P.spin q)=(fun i=>knActualQEta P.spin q i-
      (ε*sigma P r (1-q^2)/radialDelta P r)*knActualQOne 1 i) := C
    rw [R,T]
    change _ = knActualQWedge (knActualQOne 1) (knActualQEta P.spin q) i j
    unfold knActualQWedge
    dsimp only
    ring
  have JX : J.transpose*X*J=X := by
    ext i j
    rw [show X=Matrix.of (knActualQWedge (knActualQOne 2) (knActualQXi r P.spin)) from rfl,
      kn_actual_real_q_wedge_under_same_turning_columns]
    let B:=fun (u:Ix4→ℝ) j=>∑l:Ix4,u l*J l j
    change knActualQWedge (B (knActualQOne 2)) (B (knActualQXi r P.spin)) i j=_
    have R : B (knActualQOne 2)=knActualQOne 2 := QQ
    have T : B (knActualQXi r P.spin)=knActualQXi r P.spin := V
    rw [R,T]
    rfl
  change J.transpose*knActualExplicitQFaraday P.spin Qe Qm y*J=_
  rw [A y Y.1 Y.2,A x rfl rfl,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,JZ,JX]

theorem kn_actual_explicit_Q_dyonic_is_original_signed_on_true_overlap
    (P:Parameters) (ε Qe Qm:ℝ) (C:P.charge=physicalTotalKNCharge Qe Qm)
    (ε2:ε^2=1) (x:SpaceTimeModel) (hx:x∈actualKNPositiveOrientationBox (outer P)) :
    knActualSignedQDyonic P ε Qe Qm x=knActualExplicitQFaraday P.spin Qe Qm x := by
  let f:=originalKNSignedToBL P ε
  have hx' := kn_actual_signed_BL_transition_maps_same_exterior P ε hx
  have r0:0<axisRead 1 (f x):=(kn_offshell_actual_written_exterior_positivity P _ hx').1
  rw [←kn_actual_signed_Q_dyonic_is_true_BL_pull_on_same_overlap P ε Qe Qm ε2 x hx]
  unfold actualCoordinatePull
  rw [kn_actual_Q_explicit_dyonic_agrees_with_same_BL_physical_pencil P Qe Qm C (f x) r0]
  exact kn_actual_signed_Q_radial_shear_preserves_true_expressed_dyonic_tensor P ε Qe Qm x hx.1

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_real_q_wedge_under_same_turning_columns
#print axioms EMClassification.KNConverse.kn_actual_signed_Q_radial_shear_reads_all_exact_prefactors
#print axioms EMClassification.KNConverse.kn_actual_signed_Q_radial_shear_preserves_true_expressed_dyonic_tensor
#print axioms EMClassification.KNConverse.kn_actual_explicit_Q_dyonic_is_original_signed_on_true_overlap
