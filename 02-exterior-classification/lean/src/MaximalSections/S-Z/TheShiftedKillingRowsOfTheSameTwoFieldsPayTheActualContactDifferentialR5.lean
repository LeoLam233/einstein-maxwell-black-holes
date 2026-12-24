import C30RSeatHorizontalAccelerationSlots
import TOD4_HORIZONTAL_CONTACT_SLOT_R3
import integration_tod3.PairedFluxActualShiftedKillingNormalRows
import integration_tod3.PairedFluxActualKillingLapseDerivative

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux Tod3.PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section

/-- Both contact gradients are read from actual fields on the same
native room. The mixed real shifted Killing row determines the
differential of the measured lapse; the spatial curvature row has
already identified the same magnetic field. This does not differentiate
an independently assigned shift norm. The derivative of the physical
gap comes from those exact jets, and yields the original current and
the original eliminated electric row on the same graph. -/
theorem c30rTod5_same_shifted_Killing_field_with_the_two_physical_Maxwell_pairs_pays_the_entire_native_contact_differential
    (g F F₁ : Cov2) (n : SpaceTimeModel→SpaceTimeModel) (z Y : SpaceTimeModel)
    (e : Ix3→SpaceTimeModel) (X c : V3) (K : M3)
    (A b p j : SpaceTimeModel→ℝ) (ε : ℝ) (eps : ε=1 ∨ ε= -1)
    (gJ : MetricJetAt g z) (det : (g z).det<0) (sym : ∀ y,(g y).transpose=g y)
    (connection : MetricConnectionAt g z)
    (nJ : DifferentiableAt ℝ n z)
    (unit : ∀ᶠ y in 𝓝 z,chartB g y (n y) (n y)= -1)
    (stationary : ∀ᶠ t : ℝ in 𝓝 0,g (normChartLine z Y t)=g z ∧ n (normChartLine z Y t)=n z)
    (ad : DifferentiableAt ℝ A z) (bd : DifferentiableAt ℝ b z)
    (pd : DifferentiableAt ℝ p z) (jd : DifferentiableAt ℝ j z)
    (alt : ∀ i k,F z i k= -F z k i) (alt₁ : ∀ i k,F₁ z i k= -F₁ z k i)
    (killing : ∀ i k,writtenKillingTwo g (fun _=>Y) z i k=
      2*(p z*F₁ z i k+j z*physicalPointDual (g z) (F₁ z) ε i k-
        (-A z)*F z i k+b z*physicalPointDual (g z) (F z) ε i k)) :
    let T : Ix4→SpaceTimeModel := Fin.cases (n z) e
    let J := (normFrameRows T).transpose
    let E := actualPairElectricWritten F z J
    let B := actualPairMagneticWritten g F z J ε
    let E₁ := actualPairElectricWritten F₁ z J
    let B₁ := actualPairMagneticWritten g F₁ z J ε
    let N := fun y=> -chartB g y (n y) Y
    let m := fun y=>1-A y-(p y^2+j y^2)/2
    let q := fun y=>m y^2-N y^2
    let d (h : SpaceTimeModel→ℝ) : V3 := fun i=>fderiv ℝ h z (e i)
    let Ω := horizontalCurvatureMatrix c
    let a : V3 := fun i=>chartB g z (chartCovariantVectorSlot g n z (n z)) (e i)
    0<ε*J.det →
    (∀ i k,chartB g z (T i) (T k)=normDFrame i k) →
    N z≠0 →
    Y=N z • n z+∑ i,X i • e i →
    B+qRaw (p z) (j z) E₁ B₁=m z • c →
    d A=horizontalElectricDerivative (N z) X E B →
    d b=horizontalMagneticDerivative (N z) X E B →
    d p=horizontalElectricDerivative (N z) X E₁ B₁ →
    d j=horizontalMagneticDerivative (N z) X E₁ B₁ →
    (∀ i k,chartB g z (chartCovariantVectorSlot g n z (e i)) (e k)=K i k+(N z/2)*Ω i k) →
    (∀ i k,K i k=K k i) →
    (d m=N z • (E+pRaw (p z) (j z) E₁ B₁)-m z • cross3 X c) ∧
    (d N= -matrixAt K X-A z • E-b z • B-pRaw (p z) (j z) E₁ B₁-(N z/2) • cross3 X c) ∧
    ((2*N z)⁻¹ • (d q+(2*q z) • cross3 X c)=m z • (E+pRaw (p z) (j z) E₁ B₁)-N z • a) ∧
    ((2*N z)⁻¹ • d q=(m z+A z) • E+(1+m z) • pRaw (p z) (j z) E₁ B₁+
      matrixAt K X+b z • B+(N z/2-m z^2/N z) • cross3 X c) := by
  intro T J E B E₁ B₁ N m q d Ω a Jp ortho N0 split mc dfA dfb dfp dfj DN symK
  let Dn := chartCovariantVectorSlot g n z
  let Dy := chartCovariantVectorSlot g (fun _=>Y) z
  have ps := c30rJetMetricPairSym g z (sym z)
  obtain ⟨hk,_⟩ := c30rWrittenStationaryClockKillsMetricAndCommutesWithNormal
    g n z Y gJ det.ne sym nJ stationary
  have hm : ηLorentzFour=J.transpose*g z*J := by
    rw [actualHorizontal_eta_same_frame_metric]
    simpa only [J,Matrix.transpose_transpose,normFramePullMat] using
      (norm_frame_gram_from_actual_ortho g z T ortho).symm
  have shifted := (actual_shiftedKilling_normal_frame_rows g F F₁ (fun _=>Y) z J ε (-A z) (b z) (p z) (j z)
    eps det Jp hm alt alt₁ killing).1
  have mixed (i : Ix3) : chartB g z (Dy (e i)) (n z)=A z*E i+b z*B i+p z*E₁ i+j z*B₁ i := by
    have mm := shifted i
    change (J.transpose*writtenKillingTwo g (fun _=>Y) z*J) i.succ 0/2 =
      -(-A z)*E i+b z*B i+p z*E₁ i+j z*B₁ i at mm
    have r := norm_frame_pull_reads_actual_cov (writtenKillingTwo g (fun _=>Y)) z T i.succ 0
    change (J.transpose*writtenKillingTwo g (fun _=>Y) z*J) i.succ 0 =
      chartB (writtenKillingTwo g (fun _=>Y)) z (e i) (n z) at r
    rw [neg_neg,r] at mm
    change chartB (writtenKillingTwo g (fun _=>Y)) z (e i) (n z)/2=_ at mm
    have H := actual_writtenKillingTwo_on_real_mixed_directions
      g (fun _=>Y) z (e i) (n z) connection (differentiableAt_const Y) hk
    change chartB (writtenKillingTwo g (fun _=>Y)) z (e i) (n z)=2*chartB g z (Dy (e i)) (n z) at H
    rw [H] at mm
    linarith only [mm]
  have Nd : DifferentiableAt ℝ N z := by
    change DifferentiableAt ℝ (fun y=> -chartB g y (n y) Y) z
    apply DifferentiableAt.neg
    simp_rw [chartB_eval]
    exact DifferentiableAt.fun_sum (fun i _=>DifferentiableAt.fun_sum
      (fun j _=>(gJ i j).mul (((axisRead i).differentiableAt.comp z nJ).mul_const (Y j))))
  have ms : DifferentiableAt ℝ (fun y : SpaceTimeModel=>(1/2:ℝ)*(p y^2+j y^2)) z := by
    have H := ((pd.pow 2).add (jd.pow 2)).const_mul (1/2:ℝ)
    exact H
  have oneD : DifferentiableAt ℝ (fun _ : SpaceTimeModel=>(1:ℝ)) z := by fun_prop
  have mEq : m = fun y=>1-A y-(1/2:ℝ)*(p y^2+j y^2) := by
    funext y
    change 1-A y-(p y^2+j y^2)/2=_
    ring
  have md : DifferentiableAt ℝ m z := by
    rw [mEq]
    exact (oneD.sub ad).sub ms
  have Nangle (i : Ix3) : d N i= -(chartB g z (Dn (e i)) Y+chartB g z (n z) (Dy (e i))) :=
    (norm_chart_line_differentiates N (e i) Nd).unique
      (c30rNativeLeviCivitaPairAlong g n (fun _=>Y) z (e i) gJ det.ne sym nJ (differentiableAt_const Y)).neg
  have DZ (i : Ix3) : chartB g z (Dn (e i)) (n z)=0 := by
    rw [ps]
    exact c30rOriginalUnitNormalKillsActualNormalDerivative g n z (e i) gJ det.ne sym nJ unit
  have DYshape (i : Ix3) : chartB g z (Dn (e i)) Y=matrixAt K X i+(N z/2)*cross3 X c i := by
    nth_rewrite 1 [split]
    simp only [map_add,map_smul,map_sum,smul_eq_mul,DZ,mul_zero,zero_add]
    simp only [Dn,DN,matrixAt,Ω,horizontalCurvatureMatrix,cross3,Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring
  have dN : d N= -matrixAt K X-A z • E-b z • B-pRaw (p z) (j z) E₁ B₁-(N z/2) • cross3 X c := by
    funext i
    rw [Nangle i,DYshape i,ps (n z) (Dy (e i)),mixed i]
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,pRaw,Pi.add_apply]
    ring
  have dm0 : d m= -d A-p z • d p-j z • d j := by
    funext i
    let gMass : SpaceTimeModel→ℝ := fun y=>1-A y-(1/2:ℝ)*(p y^2+j y^2)
    have raw : HasFDerivAt gMass _ z :=
      ((hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) z).sub ad.hasFDerivAt).sub
        (((pd.hasFDerivAt.pow 2).add (jd.hasFDerivAt.pow 2)).const_mul (1/2:ℝ))
    have read : m=gMass := mEq
    change fderiv ℝ m z (e i)=_
    rw [read,raw.fderiv]
    norm_num [Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,d] <;> ring
  have ww := horizontalPotential_curvature_slots (N z) (m z) (p z) (j z) X c E B E₁ B₁ mc
  have dm : d m=N z • (E+pRaw (p z) (j z) E₁ B₁)-m z • cross3 X c := by
    rw [dm0,dfA,dfp,dfj]
    exact ww.1
  have acc : a=(N z)⁻¹ • d N+cross3 X c := by
    funext i
    have skew (i k : Ix3) : chartB g z (Dn (e i)) (e k)-chartB g z (Dn (e k)) (e i)=N z*Ω i k := by
      have sk : Ω k i= -Ω i k := by
        fin_cases i <;> fin_cases k <;> simp [Ω,horizontalCurvatureMatrix]
      rw [DN i k,DN k i,symK i k,sk]
      ring
    have J := c30rMeasuredKillingSplitDeterminesItsAcceleration
      g n z Y e X (N z) Ω gJ det.ne sym nJ unit stationary split skew i
    change N z*a i=d N i+N z*∑ k,X k*Ω i k at J
    have row : (∑ k,X k*Ω i k)=cross3 X c i := by
      simp only [Ω,horizontalCurvatureMatrix,cross3,Fin.sum_univ_three]
      fin_cases i <;> simp <;> ring
    rw [row] at J
    change a i=(N z)⁻¹*d N i+cross3 X c i
    apply (mul_left_cancel₀ N0)
    rw [mul_add,←mul_assoc,mul_inv_cancel₀ N0,one_mul]
    exact J
  have dq : d q=(2*m z) • d m-(2*N z) • d N := by
    funext i
    have R := ((md.hasFDerivAt.pow 2).sub (Nd.hasFDerivAt.pow 2)).fderiv
    change fderiv ℝ q z (e i)=_
    change fderiv ℝ q z=_ at R
    rw [R]
    norm_num [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,d] <;> ring
  obtain ⟨current,price⟩ := horizontalContact_flux_slots (N z) (m z) (A z) (b z) (p z) (j z)
    (cross3 X c) E B E₁ B₁ (matrixAt K X) (d N) (d m) (d q) a N0 dm dN dq acc
  exact ⟨dm,dN,current,price⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_same_shifted_Killing_field_with_the_two_physical_Maxwell_pairs_pays_the_entire_native_contact_differential
