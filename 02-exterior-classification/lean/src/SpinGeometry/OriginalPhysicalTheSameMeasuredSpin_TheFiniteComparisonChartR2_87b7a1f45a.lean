import integration_tod3.SpinActualMarkedPhysicalFibre
import integration_tod3.SpinActualNativeQuaternionTransition
import integration_tod3.RestActualSpatialKomarOrientation
import integration_tod3.RestActualSpatialTwoformCofactor

/-! Transport the existing physical hand on the doubled Spin atlas.
A transition between two measured charts can reverse coordinate
orientation, but the very same quaternion rotation has determinant
one. The actual cyclic Maxwell reader therefore uses the hand in
its receiving chart without selecting a second orientation. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Function Matrix
open EMClassification.Tod4 EMClassification.Tod3.SpinClifford EMClassification.Tod3.RestHarmonic
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem one_identical_physical_spin_coframe_cannot_choose_another_hand_on_the_same_positive_Gram
    (s t : ℝ) (su : s*s=1) (tu : t*t=1) (g : SpinRealMatrix)
    (sy : ∀i j,g i j=g j i) (pos : ∀v:Tangent,v≠0→0<spinPhysicalQuadratic g v)
    (eq : actualPhysicalOrientedSpinCoframe s g=actualPhysicalOrientedSpinCoframe t g) : s=t := by
  have d := congrArg Matrix.det eq
  rw [(actual_same_metric_oriented_frame_pair s su g sy pos).2.2.2.2.1,
    (actual_same_metric_oriented_frame_pair t tu g sy pos).2.2.2.2.1] at d
  exact mul_right_cancel₀ (actual_spin_coframe_gram_positive g sy pos).2.ne' d

theorem the_same_measured_spin_coframes_fix_the_actual_chart_determinant_hand_for_the_inward_cyclic_current
    (F : ActualC30RMarkedSpinLift A) (h : M→ℝ)
    (unit : ∀p,h p=1 ∨ h p= -1)
    (mark : ∀p y,y∈(A.chart p).target→
      F.coframe p y=actualPhysicalOrientedSpinCoframe (h p) (A.metric p y))
    (sym : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀p y,y∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (p q x : M) (xp : x∈(A.chart p).source) (xq : x∈(A.chart q).source) :
    let L := actualSpatialTransferMatrix (fderiv ℝ (A.transition p q) (A.chart p x))
    IsUnit L.det ∧ h p*L.det=h q*|L.det| := by
  intro L
  have hand (r : M) (y : SpaceModel) (hy : y∈(A.chart r).target) :
      restMassActualDetOrientation (F.coframe r y).det=h r := by
    have hn : h r*h r=1 := by
      obtain e|e := unit r <;> norm_num [e]
    rw [mark r y hy,(actual_same_metric_oriented_frame_pair (h r) hn (A.metric r y) (sym r y hy)
      (pos r y hy)).2.2.2.2.1,rest_mass_actual_det_orientation_product]
    have gp := (actual_spin_coframe_gram_positive (A.metric r y) (sym r y hy) (pos r y hy)).2
    have sg : restMassActualDetOrientation (actualSpinCoframe (A.metric r y)).det=1 := by
      rw [restMassActualDetOrientation,abs_of_pos gp,div_self gp.ne']
    rw [sg,mul_one]
    obtain e|e := unit r <;> norm_num [e,restMassActualDetOrientation]
  have ld := F.physical p q x xp xq
  change F.coframe q (A.chart q x)*L=nativeSpinQMatrix (F.lift p q x)*F.coframe p (A.chart p x) at ld
  have kd : (nativeSpinQMatrix (F.lift p q x)).det=1 := by
    rw [actual_c30r_spin_quaternion_matrix_det,F.unit p q x xp xq,one_pow]
  have det := congrArg Matrix.det ld
  rw [Matrix.det_mul,Matrix.det_mul,kd,one_mul] at det
  have hp := hand p (A.chart p x) ((A.chart p).map_source xp)
  have hq := hand q (A.chart q x) ((A.chart q).map_source xq)
  have jn : L.det≠0 := by
    intro zero
    rw [zero,mul_zero] at det
    rw [←det,restMassActualDetOrientation,zero_div] at hp
    obtain e|e := unit p <;> linarith only [hp,e]
  have hs := congrArg restMassActualDetOrientation det
  rw [rest_mass_actual_det_orientation_product,hp,hq] at hs
  have ab : restMassActualDetOrientation L.det*L.det=|L.det| := by
    have sq := sq_abs L.det
    unfold restMassActualDetOrientation
    field_simp [(abs_ne_zero.mpr jn)] <;> nlinarith only [sq]
  refine ⟨isUnit_iff_ne_zero.mpr jn,?_⟩
  calc
    h p*L.det=(h q*restMassActualDetOrientation L.det)*L.det := by rw [hs]
    _=h q*|L.det| := by rw [mul_assoc,ab]

theorem the_same_measured_spin_transition_carries_the_original_electric_cyclic_reader_with_the_receiving_coframe_hand
    (F : ActualC30RMarkedSpinLift A) (h : M→ℝ)
    (unit : ∀p,h p=1 ∨ h p= -1)
    (mark : ∀p y,y∈(A.chart p).target→
      F.coframe p y=actualPhysicalOrientedSpinCoframe (h p) (A.metric p y))
    (sym : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀p y,y∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (p q x : M) (xp : x∈(A.chart p).source) (xq : x∈(A.chart q).source)
    (B : SpinRealMatrix) (alt : ∀i j,B i j= -B j i) :
    let y := A.chart p x
    let z := A.chart q x
    let L := actualSpatialTransferMatrix (fderiv ℝ (A.transition p q) y)
    L *ᵥ (fun i=>h p*restActualSpatialCyclicDensity (L.transpose*B*L) i/Real.sqrt (A.metric p y).det)=
      (fun i=>h q*restActualSpatialCyclicDensity B i/Real.sqrt (A.metric q z).det) := by
  intro y z L
  obtain ⟨lu,hand⟩ :=
    the_same_measured_spin_coframes_fix_the_actual_chart_determinant_hand_for_the_inward_cyclic_current
      F h unit mark sym pos p q x xp xq
  have gram : A.metric p y=L.transpose*A.metric q z*L := by
    have eq := A.metricTransition p q x ⟨xp,xq⟩
    change A.metric p y=L.transpose*A.metric q (A.transition p q y)*L at eq
    rwa [A.transition_reads xp] at eq
  rw [gram]
  exact rest_actual_oriented_spatial_cyclic_true_vector_coordinates (A.metric q z) B L (h p) (h q)
    (A.metricPositive q z ((A.chart q).map_source xq)) lu hand alt

#print axioms one_identical_physical_spin_coframe_cannot_choose_another_hand_on_the_same_positive_Gram
#print axioms the_same_measured_spin_coframes_fix_the_actual_chart_determinant_hand_for_the_inward_cyclic_current
#print axioms the_same_measured_spin_transition_carries_the_original_electric_cyclic_reader_with_the_receiving_coframe_hand
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
