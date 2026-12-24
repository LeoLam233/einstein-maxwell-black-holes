import integration_tod3.SpinActualNativeFrameConnection
import integration_tod3.RestActualSpatialClosedTwoVector

/-! Positive definite true frames with the actual physical orientation.
A reflected coordinate chart is allowed: the locally constant physical
sign changes one row of the Cholesky coframe, so the true transition
has determinant +1 without assuming all native coordinates are positive. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

def actualSpinFrameOrientation (s : ℝ) : SpinRealMatrix :=
  Matrix.diagonal (fun i : Ix3=>if i=0 then s else 1)

def actualPhysicalOrientedSpinCoframe (s : ℝ) (g : SpinRealMatrix) : SpinRealMatrix :=
  actualSpinFrameOrientation s*actualSpinCoframe g

def actualPhysicalOrientedSpinFrame (s : ℝ) (g : SpinRealMatrix) : SpinRealMatrix :=
  actualSpinFrame g*actualSpinFrameOrientation s

theorem actual_spin_orientation_diagonal_exact (s : ℝ) (h : s*s=1) :
    (actualSpinFrameOrientation s).transpose=actualSpinFrameOrientation s ∧
      actualSpinFrameOrientation s*actualSpinFrameOrientation s=1 ∧
      (actualSpinFrameOrientation s).det=s := by
  refine ⟨Matrix.diagonal_transpose _,?_,?_⟩
  · rw [actualSpinFrameOrientation,Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]
  · rw [actualSpinFrameOrientation,Matrix.det_diagonal]
    simp

theorem actual_same_metric_oriented_frame_pair
    (s : ℝ) (hs : s*s=1) (g : SpinRealMatrix)
    (sym : ∀ i j,g i j=g j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic g v) :
    let P := actualPhysicalOrientedSpinCoframe s g
    let F := actualPhysicalOrientedSpinFrame s g
    P*F=1 ∧ F*P=1 ∧ P.transpose*P=g ∧ F.transpose*g*F=1 ∧
      P.det=s*(actualSpinCoframe g).det ∧ F.det=(actualSpinFrame g).det*s := by
  let D := actualSpinFrameOrientation s
  let P := actualSpinCoframe g
  let F := actualSpinFrame g
  obtain ⟨Dt,D2,Dd⟩ := actual_spin_orientation_diagonal_exact s hs
  have d0 : D.transpose=D := Dt
  have d1 : D*D=1 := D2
  have d2 : D.det=s := Dd
  obtain ⟨Pf,Fp⟩ := actual_spin_coframe_dual_exact g sym pos
  have Pg : P.transpose*P=g := (actual_spin_coframe_gram_positive g sym pos).1
  have Fg : F.transpose*g*F=1 := (actual_spin_dual_frame_reads_metric g sym pos).2
  change (D*P)*(F*D)=1 ∧ (F*D)*(D*P)=1 ∧ (D*P).transpose*(D*P)=g ∧
      (F*D).transpose*g*(F*D)=1 ∧ (D*P).det=s*P.det ∧ (F*D).det=F.det*s
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · calc
      _=D*(P*F)*D := by noncomm_ring
      _=_ := by rw [show P*F=1 from Pf,Matrix.mul_one,d1]
  · calc
      _=F*(D*D)*P := by noncomm_ring
      _=_ := by rw [d1,Matrix.mul_one,show F*P=1 from Fp]
  · rw [Matrix.transpose_mul,d0]
    calc
      _=P.transpose*(D*D)*P := by noncomm_ring
      _=_ := by rw [d1,Matrix.mul_one,Pg]
  · rw [Matrix.transpose_mul,d0]
    calc
      _=D*(F.transpose*g*F)*D := by noncomm_ring
      _=_ := by rw [Fg,Matrix.mul_one,d1]
  · rw [Matrix.det_mul,d2]
  · rw [Matrix.det_mul,d2]

theorem actual_spin_native_dual_frame_det_positive
    (g : SpinRealMatrix) (sym : ∀ i j,g i j=g j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic g v) :
    0<(actualSpinFrame g).det := by
  have p := (actual_spin_coframe_gram_positive g sym pos).2
  have E := congrArg Matrix.det (actual_spin_coframe_dual_exact g sym pos).1
  rw [Matrix.det_mul,Matrix.det_one] at E
  apply pos_of_mul_pos_left ?_ p.le
  rw [mul_comm,E]
  exact zero_lt_one

theorem actual_signed_spatial_rotation_is_SO3
    (g h J : SpinRealMatrix)
    (gd : 0<g.det)
    (gs : ∀ i j,g i j=g j i) (hs : ∀ i j,h i j=h j i)
    (gp : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic g v)
    (hp : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic h v)
    (pull : g=J.transpose*h*J)
    (s t : ℝ) (s2 : s*s=1) (t2 : t*t=1) (orient : s*J.det=t*|J.det|) :
    let P := actualPhysicalOrientedSpinCoframe s g
    let F := actualPhysicalOrientedSpinFrame s g
    let Q := actualPhysicalOrientedSpinCoframe t h
    let R := Q*J*F
    R.transpose*R=1 ∧ R.det=1 ∧ Q*J=R*P := by
  let P := actualPhysicalOrientedSpinCoframe s g
  let F := actualPhysicalOrientedSpinFrame s g
  let Q := actualPhysicalOrientedSpinCoframe t h
  let R := Q*J*F
  obtain ⟨_,Fp,_,Fg,_,Fd⟩ := actual_same_metric_oriented_frame_pair s s2 g gs gp
  obtain ⟨_,_,Qh,_,Qd,_⟩ := actual_same_metric_oriented_frame_pair t t2 h hs hp
  have J0 : J.det≠0 := by
    intro e
    have D := congrArg Matrix.det pull
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,e,zero_mul,mul_zero] at D
    exact gd.ne' D
  have ortho : R.transpose*R=1 := by
    unfold R
    rw [Matrix.transpose_mul,Matrix.transpose_mul]
    calc
      _=F.transpose*(J.transpose*(Q.transpose*Q)*J)*F := by noncomm_ring
      _=_ := by rw [show Q.transpose*Q=h from Qh,←pull,show F.transpose*g*F=1 from Fg]
  have det_R : 0<R.det := by
    have E : R.det=|J.det| *((actualSpinCoframe h).det*(actualSpinFrame g).det) := by
      unfold R
      rw [Matrix.det_mul,Matrix.det_mul,show Q.det=t*(actualSpinCoframe h).det from Qd,
        show F.det=(actualSpinFrame g).det*s from Fd]
      calc
        _=(t*(s*J.det))*((actualSpinCoframe h).det*(actualSpinFrame g).det) := by ring
        _=_ := by
          have S : t*(t*|J.det|)=|J.det| := by rw [←mul_assoc,t2,one_mul]
          rw [orient,S]
    rw [E]
    exact mul_pos (abs_pos.mpr J0) (mul_pos (actual_spin_coframe_gram_positive h hs hp).2
      (actual_spin_native_dual_frame_det_positive g gs gp))
  have d : R.det*R.det=1 := by
    have E := congrArg Matrix.det ortho
    rwa [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at E
  have p : (R.det-1)*(R.det+1)=0 := by nlinarith only [d]
  have d1 : R.det=1 := by
    rcases mul_eq_zero.mp p with h₀|h₀ <;> linarith only [det_R,h₀]
  refine ⟨ortho,d1,?_⟩
  change Q*J=(Q*J*F)*P
  rw [Matrix.mul_assoc (Q*J),show F*P=1 from Fp,Matrix.mul_one]

theorem ActualSpatialMetricAtlas.signed_rotation_reads_true_overlap
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M)
    (o : RestActualSpatialClosedOrientedTwo A)
    {p q x : M} (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source)
    (s2 : o.sign p (A.chart p x)*o.sign p (A.chart p x)=1)
    (t2 : o.sign q (A.chart q x)*o.sign q (A.chart q x)=1)
    (gs : ∀ i j,A.metric p (A.chart p x) i j=A.metric p (A.chart p x) j i)
    (hs : ∀ i j,A.metric q (A.chart q x) i j=A.metric q (A.chart q x) j i)
    (gp : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p (A.chart p x)) v)
    (hP : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric q (A.chart q x)) v) :
    let g := A.metric p (A.chart p x)
    let h := A.metric q (A.chart q x)
    let J := actualSpatialJacobian (A.transition p q) (A.chart p x)
    let s := o.sign p (A.chart p x)
    let t := o.sign q (A.chart q x)
    let P := actualPhysicalOrientedSpinCoframe s g
    let Q := actualPhysicalOrientedSpinCoframe t h
    let R := Q*J*actualPhysicalOrientedSpinFrame s g
    R.transpose*R=1 ∧ R.det=1 ∧ Q*J=R*P := by
  have H := A.metricTransition p q x ⟨hp,hq⟩
  change A.metric p (A.chart p x)=actualNativeSpatialMetricPull (A.metric q)
    (A.transition p q) (A.chart p x) at H
  unfold actualNativeSpatialMetricPull at H
  rw [A.transition_reads hp] at H
  exact actual_signed_spatial_rotation_is_SO3 _ _ _ (A.metricPositive p _ ((A.chart p).map_source hp))
    gs hs gp hP H _ _ s2 t2 (o.signChange p q x ⟨hp,hq⟩)

#print axioms actual_same_metric_oriented_frame_pair
#print axioms actual_signed_spatial_rotation_is_SO3
#print axioms ActualSpatialMetricAtlas.signed_rotation_reads_true_overlap
end
end EMClassification.Tod3.SpinClifford
