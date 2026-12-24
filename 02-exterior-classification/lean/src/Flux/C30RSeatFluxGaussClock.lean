import _native_ldh_flux_15.C30RSeatFluxGaussShape
import integration_tod3.RestActualGeodesicCoordinateGamma
import integration_tod3.StationaryActualGenericChartMetric
import integration_tod3.RestActualNativeSameClockNormal

/-!
On the actual original horizontal product the old and new spatial
charts use the identical Killing clock. In the full connection
transformation the second derivative of the rechart is spatial;
the time component of that term is zero, rather than being dropped
from the connection. This gives the ordinary shape as a genuine
covariant spatial tensor. On a fixed room the same inverse metric
makes the normal, shift, corrected shape and normal field rows
smooth, prior to imposing any equality in the Dirac argument.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic PairedGeometry
  ChartCovariance StationaryRicci Recovery
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "GMat" => Matrix Ix3 Ix3 ℝ
set_option maxHeartbeats 0
local notation "E" => SpaceTimeModel

theorem actual_Gauss_fixed_stationary_clock_reads_its_own_full_derivative
    (f : E→E) (x v : E) (fD : DifferentiableAt ℝ f x) (clock : ∀z,f z 0=z 0) :
    fderiv ℝ f x v 0=v 0 := by
  exact rest_mass_actual_first_slot_of_same_clock_jacobian f x fD (Eventually.of_forall clock) v

theorem actual_Gauss_the_true_nonlinear_second_derivative_has_no_clock_component
    (f : E→E) (x u v : E) (fC : ContDiffAt ℝ 2 f x) (clock : ∀z,f z 0=z 0) :
    fderiv ℝ (fderiv ℝ f) x u v 0=0 := by
  let ev := (axisRead (0:Ix4)).comp (ContinuousLinearMap.apply ℝ E v)
  have dd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (fC.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have e : (fun z=>ev (fderiv ℝ f z))=ᶠ[𝓝 x](fun _=>v 0) :=
    (fC.eventually (by norm_num)).mono (fun z hz=>
      actual_Gauss_fixed_stationary_clock_reads_its_own_full_derivative f z v
        (hz.differentiableAt (by norm_num)) clock)
  have D : fderiv ℝ (fun z=>ev (fderiv ℝ f z)) x=ev.comp (fderiv ℝ (fderiv ℝ f) x) :=
    (ev.hasFDerivAt.comp x dd.hasFDerivAt).fderiv
  calc
    _=(ev.comp (fderiv ℝ (fderiv ℝ f) x)) u := rfl
    _=fderiv ℝ (fun z=>ev (fderiv ℝ f z)) x u :=
      congrArg (fun J : E→L[ℝ]ℝ=>J u) D.symm
    _=0 := by rw [e.fderiv_eq,(hasFDerivAt_const (v 0) x).fderiv]; rfl

theorem actual_Gauss_the_written_ambient_connection_only_reads_the_genuine_metric_germ
    (g G : Cov2) (x : E) (same : G=ᶠ[𝓝 x]g) :
    chartGamma G x=chartGamma g x := by
  have pars (a i d : Ix4) :
      chartPartial (fun z=>G z a i) x d=chartPartial (fun z=>g z a i) x d := by
    have eq : (fun z=>G z a i)=ᶠ[𝓝 x](fun z=>g z a i) :=
      same.mono (fun z hz=>congrArg (fun B : FourMatrix=>B a i) hz)
    unfold chartPartial
    rw [eq.fderiv_eq]
  have conn (a i j : Ix4) : christoffel G x a i j=christoffel g x a i j := by
    unfold christoffel
    simp_rw [same.self_of_nhds,pars]
  simp only [chartGamma,conn]

def actualGaussOrdinaryNativeTimeShape (G : Cov2) (x : E) : GMat :=
  fun i j=>restMassTrueGraphLapse G x*christoffel G x 0 i.succ j.succ

theorem actual_Gauss_ordinary_second_form_in_the_same_true_stationary_clock_reads_both_spatial_rechart_columns_and_no_second_clock_derivative
    (g G : Cov2) (f : E→E) (x : E)
    (fC : ContDiffAt ℝ 2 f x) (fU : IsUnit (actualChartJacobian f x).det)
    (gC : MetricConnectionAt g (f x)) (gU : IsUnit (g (f x)).det) (gD : MetricJetAt g (f x))
    (same : G=ᶠ[𝓝 x]actualCoordinatePull f g) (clock : ∀z,f z 0=z 0)
    (N : restMassTrueGraphLapse G x=restMassTrueGraphLapse g (f x)) :
    let J : GMat := fun i j=>fderiv ℝ f x (eAxis j.succ) i.succ
    actualGaussOrdinaryNativeTimeShape G x=J.transpose*actualGaussOrdinaryNativeTimeShape g (f x)*J := by
  intro J
  have d := fC.differentiableAt (by norm_num)
  have H (u v : E) :
      chartGamma G x u v 0=chartGamma g (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) 0 := by
    have e := congrArg (fun w:E=>w 0)
      (rest_mass_actual_coordinate_full_Christoffel_motion g f x fC fU gC gU gD u v)
    change (fderiv ℝ f x (chartGamma (actualCoordinatePull f g) x u v)) 0 =
      chartGamma g (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) 0+
        fderiv ℝ (fderiv ℝ f) x u v 0 at e
    rw [actual_Gauss_fixed_stationary_clock_reads_its_own_full_derivative f x _ d clock,
      ←actual_Gauss_the_written_ambient_connection_only_reads_the_genuine_metric_germ (actualCoordinatePull f g) G x same,
      actual_Gauss_the_true_nonlinear_second_derivative_has_no_clock_component f x u v fC clock,add_zero] at e
    exact e
  have t (i : Ix3) : fderiv ℝ f x (eAxis i.succ) 0=0 := by
    rw [actual_Gauss_fixed_stationary_clock_reads_its_own_full_derivative f x _ d clock]
    simp [eAxis,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero i)]
  have read (F : Cov2) (z : E) (i j : Ix3) :
      chartGamma F z (eAxis i.succ) (eAxis j.succ) 0=christoffel F z 0 i.succ j.succ := by
    rw [chartGamma_coord]
    simp [eAxis,eq_comm,mul_ite,ite_mul]
  ext i j
  calc
    _=restMassTrueGraphLapse g (f x)*chartGamma g (f x)
        (fderiv ℝ f x (eAxis i.succ)) (fderiv ℝ f x (eAxis j.succ)) 0 := by
      unfold actualGaussOrdinaryNativeTimeShape
      rw [N,←read,H]
    _=_ := by
      change _ = ∑k:Ix3,(∑l:Ix3,J l i*(restMassTrueGraphLapse g (f x)*christoffel g (f x) 0 l.succ k.succ))*J k j
      rw [chartGamma_coord]
      simp only [actualGaussOrdinaryNativeTimeShape,Matrix.mul_apply,Matrix.transpose_apply,J,t,
        Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_mul,mul_zero,zero_add]
      ring

def actualGaussCorrectedNativeTimeShape (G : Cov2) (C : E→GMat) (x : E) : GMat :=
  actualGaussCorrectedCovariantShape (restMassPhysicalSpatialBlock G x)
    (actualGaussOrdinaryNativeTimeShape G x) (C x) (actualRecoveryTrueProductShift G x).ofLp
    (restMassTrueGraphLapse G x)

theorem actual_Gauss_the_corrected_native_shape_and_true_normal_one_forms_are_smooth_on_the_same_physical_source_room
    (O : Set E) (op : IsOpen O) (G F B : Cov2) (C : E→GMat)
    (gs : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) O) (lor : ∀x∈O,(G x).det<0)
    (sp : ∀x∈O,0<(restMassPhysicalSpatialBlock G x).det)
    (cs : ∀ i j,ContDiffOn ℝ ∞ (fun x=>C x i j) O)
    (fs : ∀ i j,ContDiffOn ℝ ∞ (fun x=>F x i j) O)
    (bs : ∀ i j,ContDiffOn ℝ ∞ (fun x=>B x i j) O) :
    (∀ i j,ContDiffOn ℝ ∞ (fun x=>actualGaussCorrectedNativeTimeShape G C x i j) O) ∧
    (∀ i,ContDiffOn ℝ ∞ (fun x=>actualGaussCovariantNormalOneForm (F x) (restMassTrueGraphNormal G x).ofLp i) O) ∧
    ∀ i,ContDiffOn ℝ ∞ (fun x=>actualGaussCovariantNormalOneForm (B x) (restMassTrueGraphNormal G x).ofLp i) O := by
  obtain ⟨N,n⟩:=rest_mass_true_graph_lapse_and_normal_smooth G O gs lor sp
  have nrow (i : Ix4) : ContDiffOn ℝ ∞ (fun x=>restMassTrueGraphNormal G x i) O :=
    (axisRead i).contDiff.contDiffOn.comp n (fun _ _=>Set.mem_univ _)
  have X (i : Ix3) : ContDiffOn ℝ ∞ (fun x=>(actualRecoveryTrueProductShift G x).ofLp i) O :=
    N.neg.mul (nrow i.succ)
  have hrow (i : Ix3) : ContDiffOn ℝ ∞ (fun x=>(restMassPhysicalSpatialBlock G x).mulVec
      (actualRecoveryTrueProductShift G x).ofLp i) O := by
    unfold Matrix.mulVec dotProduct
    exact ContDiffOn.sum (fun j _=>(gs i.succ j.succ).mul (X j))
  have crow (i : Ix3) : ContDiffOn ℝ ∞ (fun x=>(C x).mulVec (actualRecoveryTrueProductShift G x).ofLp i) O := by
    unfold Matrix.mulVec dotProduct
    exact ContDiffOn.sum (fun j _=>(cs i j).mul (X j))
  have ns : ContDiffOn ℝ ∞ (fun x=>(2*restMassTrueGraphLapse G x)⁻¹) O :=
    ((show ContDiffOn ℝ ∞ (fun _:E=>(2:ℝ)) O from contDiffOn_const).mul N).inv (fun y hy=>mul_ne_zero (by norm_num)
      (inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr
        (rest_mass_true_graph_inverse_time_negative G y (lor y hy) (sp y hy))))).ne')
  have con (P : Cov2) (Ps : ∀i j,ContDiffOn ℝ ∞ (fun x=>P x i j) O) (i : Ix3) :
      ContDiffOn ℝ ∞ (fun x=>actualGaussCovariantNormalOneForm (P x) (restMassTrueGraphNormal G x).ofLp i) O := by
    unfold actualGaussCovariantNormalOneForm
    exact (ContDiffOn.sum (fun a _=>(nrow a).mul (Ps a i.succ))).neg
  refine ⟨?_,con F fs,con B bs⟩
  intro i j
  have k := N.mul (actual_chartWrittenChristoffel_smooth G O op gs
    (fun x hx=>(lor x hx).ne) 0 i.succ j.succ)
  have d := ((hrow i).mul (crow j)).add ((hrow j).mul (crow i))
  exact k.sub (ns.mul d)

theorem actual_Gauss_the_identical_time_coordinate_transports_the_true_lapse_and_normal_of_both_physical_rooms
    (G g : Cov2) (f : E→E) (x : E) (d : DifferentiableAt ℝ f x)
    (same : G x=actualCoordinatePull f g x) (clock : ∀y,f y 0=y 0)
    (Gconn : MetricConnectionAt G x) (gconn : MetricConnectionAt g (f x))
    (Gl : (G x).det<0) (gl : (g (f x)).det<0)
    (Gs : 0<(restMassPhysicalSpatialBlock G x).det) (gs : 0<(restMassPhysicalSpatialBlock g (f x)).det) :
    restMassTrueGraphLapse G x=restMassTrueGraphLapse g (f x) ∧
      fderiv ℝ f x (restMassTrueGraphNormal G x)=restMassTrueGraphNormal g (f x) := by
  have sur := rest_mass_actual_lorentz_pull_forces_actual_coordinate_surjectivity g G f x d same Gl.ne
  have iso (u v : E) : chartB g (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)=chartB G x u v := by
    calc
      _=chartB (actualCoordinatePull f g) x u v := (rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots f g x d u v).symm
      _=chartB G x u v := by simp only [chartB_eval,same]
  have r := rest_mass_actual_same_clock_normal_and_lapse_covary G g x (f x) (fderiv ℝ f x)
    sur iso (fun u=>actual_Gauss_fixed_stationary_clock_reads_its_own_full_derivative f x u d clock)
    Gconn gconn Gl gl Gs gs
  exact ⟨r.1.symm,r.2.symm⟩

def actualGaussPhysicalChangeBasis (f : E→E) (x : E) : GMat :=
  fun i j=>fderiv ℝ f x (eAxis j.succ) i.succ

theorem actual_Gauss_tangent_columns_of_the_same_clock_are_entirely_spatial
    (f : E→E) (x : E) (d : DifferentiableAt ℝ f x) (clock : ∀z,f z 0=z 0) (j : Ix3) :
    fderiv ℝ f x (eAxis j.succ)=∑i:Ix3,actualGaussPhysicalChangeBasis f x i j • eAxis i.succ := by
  let v:=fderiv ℝ f x (eAxis j.succ)
  have z : v 0=0 := by
    change fderiv ℝ f x (eAxis j.succ) 0=0
    rw [actual_Gauss_fixed_stationary_clock_reads_its_own_full_derivative f x _ d clock]
    simp [eAxis,Ne.symm (Fin.succ_ne_zero j)]
  calc
    _=(∑i:Ix4,v i • eAxis i) := (sum_smul_eAxis v).symm
    _=_ := by rw [Fin.sum_univ_succ,z,zero_smul,zero_add]; rfl

theorem actual_Gauss_every_original_bilinear_form_has_the_actual_spatial_congruence_in_the_same_clock
    (F : Cov2) (f : E→E) (x : E) (d : DifferentiableAt ℝ f x) (clock : ∀z,f z 0=z 0) :
    let J:=actualGaussPhysicalChangeBasis f x
    restMassPhysicalSpatialBlock (actualCoordinatePull f F) x=J.transpose*restMassPhysicalSpatialBlock F (f x)*J := by
  intro J
  ext i j
  change actualCoordinatePull f F x i.succ j.succ=∑k:Ix3,(∑l:Ix3,J l i*(F (f x) l.succ k.succ))*J k j
  rw [actual_coordinatePull_chartB f F x d,chartB_eval]
  have t (l:Ix3) : fderiv ℝ f x (eAxis l.succ) 0=0:=by
    rw [actual_Gauss_fixed_stationary_clock_reads_its_own_full_derivative f x _ d clock]
    simp [eAxis,Ne.symm (Fin.succ_ne_zero l)]
  simp only [J,actualGaussPhysicalChangeBasis,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,t,zero_mul,mul_zero,zero_add]
  ring

theorem actual_Gauss_the_physical_normal_one_form_of_a_true_pulled_tensor_uses_the_same_spatial_change_and_no_second_frame
    (G g F : Cov2) (f : E→E) (x : E) (d : DifferentiableAt ℝ f x)
    (clock : ∀z,f z 0=z 0)
    (normal : fderiv ℝ f x (restMassTrueGraphNormal G x)=restMassTrueGraphNormal g (f x)) :
    let J:=actualGaussPhysicalChangeBasis f x
    actualGaussCovariantNormalOneForm (actualCoordinatePull f F x) (restMassTrueGraphNormal G x).ofLp=
      J.transpose.mulVec (actualGaussCovariantNormalOneForm (F (f x)) (restMassTrueGraphNormal g (f x)).ofLp) := by
  intro J
  have one (P : Cov2) (y ν : E) (i : Ix3) :
      actualGaussCovariantNormalOneForm (P y) ν.ofLp i= -chartB P y ν (eAxis i.succ) := by
    rw [chartB_eval]
    simp only [actualGaussCovariantNormalOneForm,eAxis]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    simp [mul_ite,mul_comm,mul_left_comm,eq_comm]
  funext i
  rw [one,rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots f F x d,normal,
    actual_Gauss_tangent_columns_of_the_same_clock_are_entirely_spatial f x d clock i]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,one,map_sum,map_smul,smul_eq_mul,J,
    Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  ring

theorem actual_Gauss_the_true_stationary_shift_transports_as_the_original_spatial_vector
    (G g : Cov2) (f : E→E) (x : E)
    (unitTime : fderiv ℝ f x (eAxis 0)=eAxis 0)
    (N : restMassTrueGraphLapse G x=restMassTrueGraphLapse g (f x))
    (normal : fderiv ℝ f x (restMassTrueGraphNormal G x)=restMassTrueGraphNormal g (f x)) :
    (actualGaussPhysicalChangeBasis f x).mulVec (actualRecoveryTrueProductShift G x).ofLp=
      (actualRecoveryTrueProductShift g (f x)).ofLp := by
  let ν:=restMassTrueGraphNormal G x
  let D:=fderiv ℝ f x
  have ax(i : Ix3) : (D (eAxis 0)) i.succ=0 := by
    rw [unitTime]
    simp [eAxis,Fin.succ_ne_zero]
  have read (i : Ix3) : D ν i.succ=∑j:Ix3,ν j.succ*D (eAxis j.succ) i.succ := by
    have e := congrArg (fun v:E=>((axisRead i.succ).comp D) v) (sum_smul_eAxis ν)
    rw [map_sum] at e
    simp only [map_smul,smul_eq_mul] at e
    change (∑j:Ix4,ν j*D (eAxis j) i.succ)=D ν i.succ at e
    rw [Fin.sum_univ_succ,ax,mul_zero,zero_add] at e
    exact e.symm
  funext i
  change ((actualGaussPhysicalChangeBasis f x).mulVec
    (fun j=> -restMassTrueGraphLapse G x*ν j.succ)) i =
      -restMassTrueGraphLapse g (f x)*restMassTrueGraphNormal g (f x) i.succ
  rw [N,←normal,show fderiv ℝ f x (restMassTrueGraphNormal G x) i.succ=D ν i.succ by rfl,read]
  simp only [Matrix.mulVec,dotProduct,actualGaussPhysicalChangeBasis,D,
    Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  ring

theorem actual_Gauss_the_covariant_shape_correction_uses_one_identical_tensor_congruence_on_overlapping_original_charts
    (J h K Ω : GMat) (X : V3) (N : ℝ) :
    actualGaussCorrectedCovariantShape (J.transpose*h*J) (J.transpose*K*J) (J.transpose*Ω*J) X N=
      J.transpose*actualGaussCorrectedCovariantShape h K Ω (J.mulVec X) N*J := by
  unfold actualGaussCorrectedCovariantShape
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    actual_Gauss_symmetric_covariant_shift_dyad_reads_all_true_orthonormal_slots]
  simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]

theorem actual_Gauss_two_true_rooms_compare_the_whole_pre_rigidity_shape_and_both_original_normal_fields_using_their_one_physical_change
    (G g F B Ω : Cov2) (f : E→E) (x : E)
    (fC : ContDiffAt ℝ 2 f x)
    (Gconn : MetricConnectionAt G x) (gconn : MetricConnectionAt g (f x))
    (Gl : (G x).det<0) (gl : (g (f x)).det<0)
    (Gs : 0<(restMassPhysicalSpatialBlock G x).det) (gs : 0<(restMassPhysicalSpatialBlock g (f x)).det)
    (gD : MetricJetAt g (f x))
    (same : G=ᶠ[𝓝 x]actualCoordinatePull f g)
    (clock : ∀z,f z 0=z 0) (unitTime : fderiv ℝ f x (eAxis 0)=eAxis 0) :
    let J:=actualGaussPhysicalChangeBasis f x
    let W:=restMassPhysicalSpatialBlock Ω
    let C:=restMassPhysicalSpatialBlock (actualCoordinatePull f Ω)
    let n:=restMassTrueGraphNormal G x
    let m:=restMassTrueGraphNormal g (f x)
    restMassPhysicalSpatialBlock G x=J.transpose*restMassPhysicalSpatialBlock g (f x)*J ∧
    actualGaussCorrectedNativeTimeShape G C x=J.transpose*actualGaussCorrectedNativeTimeShape g W (f x)*J ∧
    actualGaussCovariantNormalOneForm (actualCoordinatePull f F x) n.ofLp=
      J.transpose.mulVec (actualGaussCovariantNormalOneForm (F (f x)) m.ofLp) ∧
    actualGaussCovariantNormalOneForm (actualCoordinatePull f B x) n.ofLp=
      J.transpose.mulVec (actualGaussCovariantNormalOneForm (B (f x)) m.ofLp) ∧
    C x=J.transpose*W (f x)*J := by
  intro J W C n m
  have d := fC.differentiableAt (by norm_num)
  have pull := same.self_of_nhds
  have fu : IsUnit (actualChartJacobian f x).det := by
    apply isUnit_iff_ne_zero.mpr
    intro z
    apply Gl.ne
    rw [pull,actualCoordinatePull,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,z,zero_mul,mul_zero]
  obtain ⟨N,ν⟩ := actual_Gauss_the_identical_time_coordinate_transports_the_true_lapse_and_normal_of_both_physical_rooms
    G g f x d pull clock Gconn gconn Gl gl Gs gs
  have H : restMassPhysicalSpatialBlock G x=J.transpose*restMassPhysicalSpatialBlock g (f x)*J := by
    calc
      _=restMassPhysicalSpatialBlock (actualCoordinatePull f g) x :=
        congrArg (fun B : FourMatrix=>B.submatrix Fin.succ Fin.succ) pull
      _=_ := actual_Gauss_every_original_bilinear_form_has_the_actual_spatial_congruence_in_the_same_clock g f x d clock
  have K : actualGaussOrdinaryNativeTimeShape G x=J.transpose*actualGaussOrdinaryNativeTimeShape g (f x)*J :=
    actual_Gauss_ordinary_second_form_in_the_same_true_stationary_clock_reads_both_spatial_rechart_columns_and_no_second_clock_derivative
      g G f x fC fu gconn (isUnit_iff_ne_zero.mpr gl.ne) gD same clock N
  have Cv : C x=J.transpose*W (f x)*J :=
    actual_Gauss_every_original_bilinear_form_has_the_actual_spatial_congruence_in_the_same_clock Ω f x d clock
  have K' : actualGaussCorrectedNativeTimeShape G C x=J.transpose*actualGaussCorrectedNativeTimeShape g W (f x)*J := by
    unfold actualGaussCorrectedNativeTimeShape
    rw [H,K,Cv,N,actual_Gauss_the_covariant_shape_correction_uses_one_identical_tensor_congruence_on_overlapping_original_charts,
      actual_Gauss_the_true_stationary_shift_transports_as_the_original_spatial_vector G g f x unitTime N ν]
  exact ⟨H,K',actual_Gauss_the_physical_normal_one_form_of_a_true_pulled_tensor_uses_the_same_spatial_change_and_no_second_frame
    G g F f x d clock ν,actual_Gauss_the_physical_normal_one_form_of_a_true_pulled_tensor_uses_the_same_spatial_change_and_no_second_frame
    G g B f x d clock ν,Cv⟩

#print axioms actual_Gauss_two_true_rooms_compare_the_whole_pre_rigidity_shape_and_both_original_normal_fields_using_their_one_physical_change

#print axioms actual_Gauss_the_identical_time_coordinate_transports_the_true_lapse_and_normal_of_both_physical_rooms
#print axioms actual_Gauss_every_original_bilinear_form_has_the_actual_spatial_congruence_in_the_same_clock
#print axioms actual_Gauss_the_physical_normal_one_form_of_a_true_pulled_tensor_uses_the_same_spatial_change_and_no_second_frame
#print axioms actual_Gauss_the_true_stationary_shift_transports_as_the_original_spatial_vector
#print axioms actual_Gauss_the_covariant_shape_correction_uses_one_identical_tensor_congruence_on_overlapping_original_charts

#print axioms actual_Gauss_ordinary_second_form_in_the_same_true_stationary_clock_reads_both_spatial_rechart_columns_and_no_second_clock_derivative
#print axioms actual_Gauss_the_corrected_native_shape_and_true_normal_one_forms_are_smooth_on_the_same_physical_source_room
end
end EMClassification.Tod3.SpinEnd

