import integration_tod3.SpinActualGrowingPhysicalBulkDefectBudget
import integration_tod3.SpinActualOuterScaledMetricFrameBounds
import integration_tod3.SpinActualSpatialAtlasScalar
import integration_tod3.RecoveryActualTheSamePhysicalZeroSpinCostOnTheLocalNativeSectionForcesItsOriginalSpacetimePrimitive

/-!
The original geometric defect has a formula in the actual covariant
spatial tensors. Its scalar is independent of the chosen original
positive orthonormal frame. In particular, across different Gauss
source rooms one does not need a smooth choice of the pointwise
Dirac witness. The coercivity factor depends only on the original
potential, lapse, and the very same mass.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic PairedGeometry
  EMClassification.PairedFlux SpatialChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "GMat" => Matrix Ix3 Ix3 ℝ
set_option maxHeartbeats 0

theorem actual_paired_coercivity_weight_is_continuous_from_the_same_slot_native_potential_lapse_and_mass
    {X : Type*} [TopologicalSpace X] (S : X→ActualPairSlot)
    (P : Continuous (fun x=>(S x).p)) (N : Continuous (fun x=>(S x).n))
    (M : Continuous (fun x=>(S x).m)) :
    Continuous (fun x=>commonDefectWeight (S x)) := by
  have δ : Continuous (fun x=>(S x).δ) :=
    (P.add_const 2).inv₀ (fun x=>(by linarith only [(S x).denominator] : 0<(S x).p+2).ne')
  have rEq (x : X) : (S x).r=Real.sqrt (2*((S x).p+1-(S x).m)) := by
    unfold ActualPairSlot.r ActualPairSlot.u
    apply congrArg Real.sqrt
    linarith only [(S x).m_exact]
  have r : Continuous (fun x=>(S x).r) := by
    rw [show (fun x=>(S x).r)=(fun x=>Real.sqrt (2*((S x).p+1-(S x).m))) from funext rEq]
    exact Real.continuous_sqrt.comp (((P.add_const 1).sub M).const_mul 2)
  have σ : Continuous (fun x=>(S x).σ) := N.mul δ
  have t : Continuous (fun x=>(S x).t) := continuous_const.mul σ
  have rho : Continuous (fun x=>(S x).ρ) := continuous_const.sub δ
  have Rp : ∀ x,1+(S x).r^2≠0 := fun x=>(by positivity : 0<1+(S x).r^2).ne'
  have T (z : X→ℝ) (zc : Continuous z) (Z : ∀ x,(S x).t≤z x ∧ z x≤1) :
      Continuous (fun x=>defectWeight (S x) (z x)) := by
    have az : Continuous (fun x=>Az (S x).σ (z x)) := continuous_const.add (σ.mul zc)
    have dz : Continuous (fun x=>Dz (S x).r (S x).δ (S x).σ (z x)) := by
      unfold Dz
      exact ((continuous_const.add (r.pow 2)).mul ((((continuous_const.mul rho).sub (rho.pow 2)).sub
        (continuous_const.mul (σ.pow 2))).add (((continuous_const.mul rho).mul σ).mul zc))).sub
        ((r.pow 2).mul (az.pow 2))
    have dpos (x : X) : Dz (S x).r (S x).δ (S x).σ (z x)≠0 :=
      ((S x).same_fields_last_square_positive (Z x).1 (Z x).2).ne'
    have B : Continuous (fun x=>1+(S x).r^2) := continuous_const.add (r.pow 2)
    have F : Continuous (fun x=>squareShift (S x) (z x)) := ((r.mul az).div B Rp).sub (r.mul δ)
    unfold defectWeight
    exact (continuous_const.add (continuous_const.div B Rp)).add
      ((((continuous_const.mul (F.pow 2)).add (continuous_const.mul (δ.pow 2))).mul B).div dz dpos)
  have ht (x : X) : (S x).t≤1 := by
    have h := (S x).alpha_fits.2.1.trans (S x).alpha_fits.2.2
    have s : (S x).σ≤1 := by
      unfold ActualPairSlot.ρ at h
      linarith only [h,(S x).δ_pos]
    change (4/5:ℝ)*(S x).σ≤1
    exact (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ)≤4/5)).trans (by norm_num)
  exact (T _ t (fun x=>⟨le_rfl,ht x⟩)).add (T _ continuous_const (fun x=>⟨ht x,le_rfl⟩))

def actualGaussCovariantSquare (h k : GMat) : ℝ :=
  Matrix.trace (k.transpose*h⁻¹*k*h⁻¹)

theorem actual_Gauss_orthonormal_Gram_frame_pushes_its_own_Euclidean_metric_to_the_original_inverse
    (h L : GMat) (hU : IsUnit h.det) (frame : L.transpose*h*L=1) :
    L*L.transpose=h⁻¹ := by
  have lU : IsUnit L.det := by
    apply isUnit_iff_ne_zero.mpr
    intro z
    have e := congrArg Matrix.det frame
    simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one,z,zero_mul,mul_zero] at e
    exact zero_ne_one e
  have row : L.transpose*h=L⁻¹ := by
    calc
      _=(L.transpose*h)*(L*L⁻¹) := by rw [Matrix.mul_nonsing_inv _ lU,Matrix.mul_one]
      _=L⁻¹ := by rw [←Matrix.mul_assoc,frame,Matrix.one_mul]
  calc
    _=(L*L.transpose)*(h*h⁻¹) := by rw [Matrix.mul_nonsing_inv _ hU,Matrix.mul_one]
    _=h⁻¹ := by
      rw [←Matrix.mul_assoc,Matrix.mul_assoc L L.transpose h,row,Matrix.mul_nonsing_inv _ lU,Matrix.one_mul]

theorem actual_Gauss_matrix_square_is_the_true_trace_norm (K : GMat) :
    matrixSq K=Matrix.trace (K.transpose*K) := by
  unfold matrixSq matrixDot Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem actual_Gauss_covariant_square_is_the_same_Euclidean_norm_in_every_true_orthonormal_spatial_frame
    (h L k : GMat) (hU : IsUnit h.det) (frame : L.transpose*h*L=1) :
    matrixSq (L.transpose*k*L)=actualGaussCovariantSquare h k := by
  have G := actual_Gauss_orthonormal_Gram_frame_pushes_its_own_Euclidean_metric_to_the_original_inverse h L hU frame
  rw [actual_Gauss_matrix_square_is_the_true_trace_norm,actualGaussCovariantSquare]
  have b : (L.transpose*k*L).transpose*(L.transpose*k*L)=
      (L.transpose*(k.transpose*(L*L.transpose)*k))*L := by
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  rw [b,Matrix.trace_mul_comm _ L]
  have c : L*(L.transpose*(k.transpose*(L*L.transpose)*k))=
      (L*L.transpose)*(k.transpose*(L*L.transpose)*k) := (Matrix.mul_assoc L L.transpose (k.transpose*(L*L.transpose)*k)).symm
  rw [c,G,Matrix.trace_mul_comm h⁻¹]

theorem actual_Gauss_one_form_square_reads_its_own_inverse_metric_in_every_true_orthonormal_spatial_frame
    (h L : GMat) (hU : IsUnit h.det) (frame : L.transpose*h*L=1) (v : V3) :
    sq3 (L.transpose.mulVec v)=spinPhysicalQuadratic h⁻¹ v := by
  have G := actual_Gauss_orthonormal_Gram_frame_pushes_its_own_Euclidean_metric_to_the_original_inverse h L hU frame
  change dot3 (L.transpose.mulVec v) (L.transpose.mulVec v)=_
  rw [actual_spin_transpose_pairing_mulVec,Matrix.mulVec_mulVec,G,actual_spin_physical_quadratic_reads_dot_mulVec]

theorem actual_Gauss_native_axial_square_is_half_the_unoriented_skew_tensor_square
    (Ω : GMat) (skew : Ω.transpose= -Ω) :
    sq3 (horizontalCurvatureDensityRead 1 Ω)=matrixSq Ω/2 := by
  have s (i j : Ix3) : Ω j i= -Ω i j := congrFun (congrFun skew i) j
  have z0 : Ω 0 0=0 := by linarith only [s 0 0]
  have z1 : Ω 1 1=0 := by linarith only [s 1 1]
  have z2 : Ω 2 2=0 := by linarith only [s 2 2]
  simp [sq3,dot3,horizontalCurvatureDensityRead,horizontalCyclicFirst,horizontalCyclicSecond,
    matrixSq,matrixDot,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,z0,z1,z2,
    s 1 2,s 2 0,s 0 1]
  ring

def actualGaussCovariantDefect (h K : GMat) (e b : V3) (Ω : GMat) : ℝ :=
  actualGaussCovariantSquare h K+spinPhysicalQuadratic h⁻¹ e+
    spinPhysicalQuadratic h⁻¹ b+actualGaussCovariantSquare h Ω/2

theorem actual_Gauss_defect_is_the_same_original_shape_two_electromagnetic_and_curvature_norms_without_any_frame_choices
    (S : ActualPairSlot) (h L K Ω : GMat) (e b : V3) (hU : IsUnit h.det)
    (frame : L.transpose*h*L=1) (skew : Ω.transpose= -Ω)
    (shape : S.K₂=matrixSq (L.transpose*K*L))
    (elec : S.E₁=L.transpose.mulVec e) (magn : S.B₁=L.transpose.mulVec b)
    (curv : S.c=horizontalCurvatureDensityRead 1 (L.transpose*Ω*L)) :
    defectQuadratic S=actualGaussCovariantDefect h K e b Ω := by
  have sw : (L.transpose*Ω*L).transpose= -(L.transpose*Ω*L) := by
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,skew,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  unfold defectQuadratic actualGaussCovariantDefect
  rw [shape,elec,magn,curv,actual_Gauss_native_axial_square_is_half_the_unoriented_skew_tensor_square _ sw,
    actual_Gauss_covariant_square_is_the_same_Euclidean_norm_in_every_true_orthonormal_spatial_frame h L K hU frame,
    actual_Gauss_one_form_square_reads_its_own_inverse_metric_in_every_true_orthonormal_spatial_frame h L hU frame e,
    actual_Gauss_one_form_square_reads_its_own_inverse_metric_in_every_true_orthonormal_spatial_frame h L hU frame b,
    actual_Gauss_covariant_square_is_the_same_Euclidean_norm_in_every_true_orthonormal_spatial_frame h L Ω hU frame]


theorem actual_Gauss_the_native_covariant_defect_scalar_is_smooth_on_its_true_positive_Gram_room
    (U : Set SpaceModel) (h K Ω : SpaceModel→GMat) (e b : SpaceModel→V3)
    (hs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) U)
    (hU : ∀ y∈U,IsUnit (h y).det)
    (ks : ∀ i j,ContDiffOn ℝ ∞ (fun y=>K y i j) U)
    (cs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>Ω y i j) U)
    (es : ∀ i,ContDiffOn ℝ ∞ (fun y=>e y i) U)
    (bs : ∀ i,ContDiffOn ℝ ∞ (fun y=>b y i) U) :
    ContDiffOn ℝ ∞ (fun y=>actualGaussCovariantDefect (h y) (K y) (e y) (b y) (Ω y)) U := by
  let H := fun y=>(h y)⁻¹
  have Hs (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>H y i j) U :=
    actualMatrix_inverse_coefficient_contDiffOn U h hs (fun y hy=>isUnit_iff_ne_zero.mp (hU y hy)) i j
  have form (k : SpaceModel→GMat)
      (ss : ∀ i j,ContDiffOn ℝ ∞ (fun y=>k y i j) U) :
      ContDiffOn ℝ ∞ (fun y=>actualGaussCovariantSquare (h y) (k y)) U := by
    let t := fun y=>(k y).transpose
    have ts (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>t y i j) U := ss j i
    have a := actual_spatial_matrix_mul_smoothOn t H U ts Hs
    have c := actual_spatial_matrix_mul_smoothOn (fun y=>t y*H y) k U a ss
    have d := actual_spatial_matrix_mul_smoothOn (fun y=>t y*H y*k y) H U c Hs
    unfold actualGaussCovariantSquare Matrix.trace
    exact ContDiffOn.sum (fun i _=>d i i)
  have cov (v : SpaceModel→V3)
      (vs : ∀ i,ContDiffOn ℝ ∞ (fun y=>v y i) U) :
      ContDiffOn ℝ ∞ (fun y=>spinPhysicalQuadratic (h y)⁻¹ (v y)) U := by
    unfold spinPhysicalQuadratic
    exact ContDiffOn.sum (fun i _=>ContDiffOn.sum (fun j _=>((Hs i j).mul (vs i)).mul (vs j)))
  exact (((form K ks).add (cov e es)).add (cov b bs)).add ((form Ω cs).div_const 2)

theorem actual_Gauss_the_defect_is_continuous_from_the_original_covariant_tensor_rows_in_each_actual_chart
    {M : Type*} [TopologicalSpace M] (C : ActualSpatialMetricAtlas M) (S : M→ActualPairSlot)
    (sym : ∀ p y,y∈(C.chart p).target→∀ i j,C.metric p y i j=C.metric p y j i)
    (pos : ∀ p y,y∈(C.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (C.metric p y) v)
    (source : ∀ p,
      ∃ (K Ω : SpaceModel→GMat) (e b : SpaceModel→V3),
        (∀ i j,ContDiffOn ℝ ∞ (fun y=>K y i j) (C.chart p).target) ∧
        (∀ i j,ContDiffOn ℝ ∞ (fun y=>Ω y i j) (C.chart p).target) ∧
        (∀ i,ContDiffOn ℝ ∞ (fun y=>e y i) (C.chart p).target) ∧
        (∀ i,ContDiffOn ℝ ∞ (fun y=>b y i) (C.chart p).target) ∧
        ∀ y∈(C.chart p).target,let q:=(C.chart p).symm y
        ∃ L : GMat,L.transpose*C.metric p y*L=1 ∧ (Ω y).transpose= -(Ω y) ∧
          (S q).K₂=matrixSq (L.transpose*K y*L) ∧
          (S q).E₁=L.transpose.mulVec (e y) ∧ (S q).B₁=L.transpose.mulVec (b y) ∧
          (S q).c=horizontalCurvatureDensityRead 1 (L.transpose*Ω y*L)) :
    Continuous (fun q=>defectQuadratic (S q)) := by
  rw [continuous_iff_continuousAt]
  intro p
  let ch := C.chart p
  let U := ch.target
  have hp : p∈ch.source := C.memSource p
  have hy : ch p∈U := ch.map_source hp
  have H (y : SpaceModel) (h : y∈U) : IsUnit (C.metric p y).det :=
    actual_native_spin_h_det_unit (C.metric p y) (sym p y h) (pos p y h)
  obtain ⟨K,Ω,e,b,ks,cs,es,bs,rows⟩ := source p
  let d := fun y=>actualGaussCovariantDefect (C.metric p y) (K y) (e y) (b y) (Ω y)
  have ds : ContDiffOn ℝ ∞ d U :=
    actual_Gauss_the_native_covariant_defect_scalar_is_smooth_on_its_true_positive_Gram_room
      U (C.metric p) K Ω e b (C.metricSmooth p) H ks cs es bs
  have ca : ContinuousAt (d ∘ ch) p :=
    (ds.continuousOn.continuousAt (ch.open_target.mem_nhds hy)).comp
      (ch.continuousOn.continuousAt (ch.open_source.mem_nhds hp))
  apply ca.congr
  filter_upwards [ch.open_source.eventually_mem hp] with q hq
  have yq := ch.map_source hq
  obtain ⟨L,gram,skew,shape,elec,magn,curv⟩ := rows (ch q) yq
  rw [ch.left_inv hq] at shape elec magn curv
  exact (actual_Gauss_defect_is_the_same_original_shape_two_electromagnetic_and_curvature_norms_without_any_frame_choices
    (S q) (C.metric p (ch q)) L (K (ch q)) (Ω (ch q)) (e (ch q)) (b (ch q))
    (H _ yq) gram skew shape elec magn curv).symm

#print axioms actual_Gauss_the_defect_is_continuous_from_the_original_covariant_tensor_rows_in_each_actual_chart
#print axioms actual_paired_coercivity_weight_is_continuous_from_the_same_slot_native_potential_lapse_and_mass
#print axioms actual_Gauss_defect_is_the_same_original_shape_two_electromagnetic_and_curvature_norms_without_any_frame_choices
end
end EMClassification.Tod3.SpinEnd
