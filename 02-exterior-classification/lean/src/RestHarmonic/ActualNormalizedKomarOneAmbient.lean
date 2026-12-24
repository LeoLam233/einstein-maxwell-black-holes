import integration_tod3.RestActualKomarRestScaleTransportFull
import integration_tod3.RestActualOriginalKomarNative

/-! Direct bridge from the original ambient Komar field to an
arbitrary genuine written chart whose distinguished time vector
is the actual normalized original T. No previous stationary
written chart or new charge gauge is needed. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem rest_mass_actual_ambient_Killing_two_true_rest_scale
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (f : SpaceTimeModel→SpaceTimeModel) (V : Set SpaceTimeModel)
    (O : IsOpen V) (F : ContDiffOn ℝ ∞ f V)
    (maps : MapsTo f V (extChartAt STModel p).target)
    (c : ℝ) (time : ∀ y∈V,fderiv ℝ f y (eAxis 0)=c • writtenGenerator H.flow p (f y))
    (x : SpaceTimeModel) (hx : x∈V) :
    let g := coordTensor H.g p
    restWrittenTimeExterior (actualCoordinatePull f g) x=
      c • actualCoordinatePull f (coordTensor (actualOriginalKillingTensor H) p) x := by
  let U := (extChartAt STModel p).target
  let g := coordTensor H.g p
  let v := writtenGenerator H.flow p
  let a : WrittenCovector := fun y=>chartB g y (v y)
  let ac : WrittenCovector := fun y=>c • a y
  let K := writtenKillingTwo g v
  let J := coordTensor (actualOriginalKillingTensor H) p
  have Ou : IsOpen U := isOpen_extChartAt_target (I:=STModel) p
  have f2 := ((F x hx).contDiffAt (O.mem_nhds hx)).of_le (show (2:WithTop ENat)≤∞ by simp)
  have gC : ContDiffOn ℝ ∞ (chartB g) U :=
    actual_chartMetricCLM_smooth g U (actualWrittenMetric_coefficient_contDiffOn H.g H.g_smooth p)
  have vC := rest_mass_actual_original_Killing_generator_smooth H p
  have aD : DifferentiableAt ℝ a (f x) :=
    (((gC _ (maps hx)).contDiffAt (Ou.mem_nhds (maps hx))).differentiableAt (by simp)).clm_apply
      (((vC _ (maps hx)).contDiffAt (Ou.mem_nhds (maps hx))).differentiableAt (by simp))
  have acD : DifferentiableAt ℝ ac (f x) := by
    have k : DifferentiableAt ℝ (fun _ : SpaceTimeModel=>c) (f x) := differentiableAt_const c
    exact k.smul aD
  have E (i : Ix4) :
      (fun y=>writtenStationaryY (actualCoordinatePull f g) y i)=ᶠ[𝓝 x]
        (fun y=>sectionPullOne f ac y (eAxis i)) := by
    filter_upwards [O.mem_nhds hx] with y hy
    have d := ((F y hy).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)
    change (actualCoordinatePull f g y 0 i)=_
    rw [actual_coordinatePull_chartB f g y d 0 i,time y hy,map_smul]
    rfl
  have R (i j : Ix4) :
      chartPartial (fun y=>writtenStationaryY (actualCoordinatePull f g) y j) x i=
        chartPartial (fun y=>sectionPullOne f ac y (eAxis j)) x i := by
    unfold chartPartial
    rw [(E j).fderiv_eq]
  have Fscale : writtenZetaExterior (fun y j=>ac y (eAxis j)) (f x)=c • K (f x) := by
    ext i j
    have RR (i j : Ix4) : chartPartial (fun y=>ac y (eAxis j)) (f x) i=
        c*chartPartial (fun y=>writtenKillingOne g v y j) (f x) i := by
      let L := ContinuousLinearMap.apply ℝ ℝ (eAxis j)
      have dj : DifferentiableAt ℝ (fun y=>writtenKillingOne g v y j) (f x) :=
        L.differentiableAt.comp (f x) aD
      have h : (fun y=>ac y (eAxis j))=(fun y=>c*writtenKillingOne g v y j) := rfl
      unfold chartPartial
      rw [h,(dj.hasFDerivAt.const_mul c).fderiv,_root_.smul_apply,smul_eq_mul]
    change chartPartial (fun y=>ac y (eAxis j)) (f x) i-
      chartPartial (fun y=>ac y (eAxis i)) (f x) j=_
    rw [RR,RR]
    change c*chartPartial (fun y=>writtenKillingOne g v y j) (f x) i-
      c*chartPartial (fun y=>writtenKillingOne g v y i) (f x) j=
      c*(chartPartial (fun y=>writtenKillingOne g v y j) (f x) i-
        chartPartial (fun y=>writtenKillingOne g v y i) (f x) j)
    ring
  have KJ : K (f x)=J (f x) := by
    ext i j
    exact (actualKillingTwo_is_exteriorOne H p (f x) (maps hx) i j).symm
  ext i j
  change chartPartial (fun y=>writtenStationaryY (actualCoordinatePull f g) y j) x i-
    chartPartial (fun y=>writtenStationaryY (actualCoordinatePull f g) y i) x j=_
  rw [R,R]
  have D := actual_exterior_covector_chart_pull ac f x f2 acD i j
  change chartPartial (fun y=>sectionPullOne f ac y (eAxis j)) x i-
    chartPartial (fun y=>sectionPullOne f ac y (eAxis i)) x j=_ at D
  rw [D]
  unfold actualCoordinatePull
  rw [Fscale,KJ,Matrix.mul_smul,Matrix.smul_mul]

theorem rest_mass_actual_normalized_written_Komar_reads_one_ambient_form
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (a b : M→ℝ) (p : M) (f : SpaceTimeModel→SpaceTimeModel) (V : Set SpaceTimeModel)
    (O : IsOpen V) (F : ContDiffOn ℝ ∞ f V)
    (maps : MapsTo f V (extChartAt STModel p).target)
    (c : ℝ) (time : ∀ y∈V,fderiv ℝ f y (eAxis 0)=c • writtenGenerator H.flow p (f y))
    (x : SpaceTimeModel) (hx : x∈V) (out : (extChartAt STModel p).symm (f x)∈H.outside)
    (σ : ℝ) (σu : σ=1 ∨ σ= -1) (ori : 0<o.sign p (f x)*σ*(actualChartJacobian f x).det) :
    let g := actualCoordinatePull f (coordTensor H.g p)
    let B := actualCoordinatePull f (coordTensor H.F p)
    let ψ := fun y=>(extChartAt STModel p).symm (f y)
    restActualWrittenCorrectedKomarIm g B (fun y=>c*a (ψ y)) (fun y=>c*b (ψ y)) σ x=
      c • actualCoordinatePull f (coordTensor (actualCorrectedTwistTwo H o a b) p) x := by
  let e := extChartAt STModel p
  let g := coordTensor H.g p
  let B := coordTensor H.F p
  let K := coordTensor (actualOriginalKillingTensor H) p
  let g' := actualCoordinatePull f g
  let B' := actualCoordinatePull f B
  let G := coordTensor (actualOrientedDual o H.g H.F) p
  let L := coordTensor (actualOrientedDual o H.g (actualOriginalKillingTensor H)) p
  let εold := o.sign p (f x)
  have εoldu := o.sign_unit p (f x) (maps hx) out
  have neg := actualWritten_lorentz_det_negative H.g H.lorentz p (maps hx)
  have Hodge (B : Cov2) := rest_mass_actual_signed_hodge_chart_covariance g B f x εold σ εoldu σu neg ori
  have Lold : restWrittenSignedDual εold g K (f x)=L (f x) := by
    ext i j
    exact (actualOrientedDual_chart_receipt o H.g (actualOriginalKillingTensor H) H.lorentz p _ (maps hx) out i j).symm
  have Gold : restWrittenSignedDual εold g B (f x)=G (f x) := by
    ext i j
    exact (actualOrientedDual_chart_receipt o H.g H.F H.lorentz p _ (maps hx) out i j).symm
  have Kx := rest_mass_actual_ambient_Killing_two_true_rest_scale H p f V O F maps c time x hx
  change restWrittenTimeExterior g' x=c • actualCoordinatePull f K x at Kx
  have Lnew : restWrittenSignedDual σ g' (restWrittenTimeExterior g') x=c • actualCoordinatePull f L x := by
    have H := actual_hodge_point_congr g' (restWrittenTimeExterior g') (fun y=>c • actualCoordinatePull f K y) x Kx
    have R : restWrittenSignedDual σ g' (restWrittenTimeExterior g') x=
        restWrittenSignedDual σ g' (fun y=>c • actualCoordinatePull f K y) x := by
      ext i j
      exact congrArg (fun A : Matrix Ix4 Ix4 ℝ=>σ*A i j) H
    rw [R,rest_mass_actual_signed_hodge_source_constant,Hodge K,actual_coordinatePull_point_congr _ _ _ _ Lold]
  have Gnew : restWrittenSignedDual σ g' B' x=actualCoordinatePull f G x := by
    rw [Hodge B,actual_coordinatePull_point_congr _ _ _ _ Gold]
  ext i j
  change restActualWrittenCorrectedKomarIm g' B' (fun y=>c*a (e.symm (f y))) (fun y=>c*b (e.symm (f y))) σ x i j=_
  rw [←show actualOldCorrectedIm H o a b p=coordTensor (actualCorrectedTwistTwo H o a b) p from
    funext (actualOldCorrectedIm_is_physical H o a b p)]
  unfold actualOldCorrectedIm
  rw [Matrix.smul_apply,smul_eq_mul,actual_coordinatePull_corrected L G B (a ∘ e.symm) (fun y=> -b (e.symm y)) f x i j]
  simp only [restActualWrittenCorrectedKomarIm,Matrix.of_apply,Lnew,Gnew,Matrix.smul_apply,smul_eq_mul]
  change c*actualCoordinatePull f L x i j-
    2*(c*a (e.symm (f x))*actualCoordinatePull f G x i j-c*b (e.symm (f x))*B' x i j)=
    c*(actualCoordinatePull f L x i j-
      2*(a (e.symm (f x))*actualCoordinatePull f G x i j+(-b (e.symm (f x)))*B' x i j))
  ring

#print axioms rest_mass_actual_ambient_Killing_two_true_rest_scale
#print axioms rest_mass_actual_normalized_written_Komar_reads_one_ambient_form
end
end EMClassification.Tod3.RestHarmonic
