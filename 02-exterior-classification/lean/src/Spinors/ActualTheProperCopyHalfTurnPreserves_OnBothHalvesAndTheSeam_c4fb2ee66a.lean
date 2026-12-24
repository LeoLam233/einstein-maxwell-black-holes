import integration_tod3.SpinActualMarkedPreliftCorrection
import integration_tod3.SpinActualPhysicalOrientationFrame

/-! A copied three-dimensional coframe with all three axes negated
has the right orientation but is not the one-axis native orientation
convention of the Gauss identities. The difference is the fixed
proper half-turn about the first axis. Insert its unit quaternion on
each copied chart, transforming all overlap quaternions of the same
spin bundle. The original and seam charts keep their exact lift data;
neither the metric nor Maxwell is changed. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Matrix Tod4 PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 21000000

local infixl:70 " ⬝q " => nativeSpinQProduct

private theorem actual_chart_constant_gauge_product_smooth
    (V : Set SpaceModel) (u v : SpaceModel→NativeSpinQuaternion)
    (us : ContDiffOn ℝ ∞ (fun y=>(u y).1) V) (uv : ∀ i,ContDiffOn ℝ ∞ (fun y=>(u y).2 i) V)
    (vs : ContDiffOn ℝ ∞ (fun y=>(v y).1) V) (vv : ∀ i,ContDiffOn ℝ ∞ (fun y=>(v y).2 i) V) :
    ContDiffOn ℝ ∞ (fun y=>(u y ⬝q v y).1) V ∧
    ∀i,ContDiffOn ℝ ∞ (fun y=>(u y ⬝q v y).2 i) V := by
  constructor
  · change ContDiffOn ℝ ∞ (fun y=>(u y).1*(v y).1-
        ((u y).2 0*(v y).2 0+(u y).2 1*(v y).2 1+(u y).2 2*(v y).2 2)) V
    exact (us.mul vs).sub ((((uv 0).mul (vv 0)).add ((uv 1).mul (vv 1))).add ((uv 2).mul (vv 2)))
  · intro i
    have c (j : Ix3) : ContDiffOn ℝ ∞ (fun y=>cross3 (u y).2 (v y).2 j) V := by
      fin_cases j
      · exact ((uv 1).mul (vv 2)).sub ((uv 2).mul (vv 1))
      · exact ((uv 2).mul (vv 0)).sub ((uv 0).mul (vv 2))
      · exact ((uv 0).mul (vv 1)).sub ((uv 1).mul (vv 0))
    change ContDiffOn ℝ ∞ (fun y=>(u y).1*(v y).2 i+(v y).1*(u y).2 i-
        cross3 (u y).2 (v y).2 i) V
    exact ((us.mul (vv i)).add (vs.mul (uv i))).sub (c i)

def actualSpinChartConstantGaugeTransition (a b q : NativeSpinQuaternion) : NativeSpinQuaternion :=
  b ⬝q q ⬝q nativeSpinQConj a

private theorem actual_spin_chart_constant_gauge_cancels_the_same_middle_quaternion
    (a b c q p : NativeSpinQuaternion) (bu : nativeSpinQNorm b=1) :
    actualSpinChartConstantGaugeTransition b c q ⬝q actualSpinChartConstantGaugeTransition a b p =
      actualSpinChartConstantGaugeTransition a c (q ⬝q p) := by
  let d := nativeSpinQConj a
  let e := nativeSpinQConj b
  have one : e ⬝q b=actualSpinQOne :=
    (actual_native_spin_quaternion_action_unit_inverse b bu).2
  change ((c ⬝q q) ⬝q e) ⬝q ((b ⬝q p) ⬝q d)=(c ⬝q (q ⬝q p)) ⬝q d
  calc
    _=(c ⬝q q) ⬝q (e ⬝q ((b ⬝q p) ⬝q d)) :=
      actual_spin_quaternion_product_assoc (c ⬝q q) e ((b ⬝q p) ⬝q d)
    _=(c ⬝q q) ⬝q (((e ⬝q b) ⬝q p) ⬝q d) := by
      rw [actual_spin_quaternion_product_assoc e b p,actual_spin_quaternion_product_assoc e (b ⬝q p) d]
    _=(c ⬝q q) ⬝q (p ⬝q d) := by rw [one,(actual_native_spin_quaternion_unit_identity p).1]
    _=((c ⬝q q) ⬝q p) ⬝q d :=
      (actual_spin_quaternion_product_assoc (c ⬝q q) p d).symm
    _=_ := by rw [actual_spin_quaternion_product_assoc c q p]

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def ActualC30RMarkedSpinLift.actualChartConstantGauge
    (F : ActualC30RMarkedSpinLift A) (Q : M→NativeSpinQuaternion)
    (unitQ : ∀ p,nativeSpinQNorm (Q p)=1) : ActualC30RMarkedSpinLift A := by
  let P := fun p y=>nativeSpinQMatrix (Q p)*F.coframe p y
  let L := fun p q x=>actualSpinChartConstantGaugeTransition (Q p) (Q q) (F.lift p q x)
  have units (p q x : M) (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
      nativeSpinQNorm (L p q x)=1 := by
    simp only [L,actualSpinChartConstantGaugeTransition,actual_spin_quaternion_norm_product,
      actual_native_quaternion_conj_norm,unitQ,F.unit p q x hp hq,one_mul]
  have ident (p x : M) (hx : x∈(A.chart p).source) : L p p x=actualSpinQOne := by
    unfold L actualSpinChartConstantGaugeTransition
    rw [F.identity p x hx,(actual_native_spin_quaternion_unit_identity (Q p)).2]
    exact (actual_native_spin_quaternion_action_unit_inverse (Q p) (unitQ p)).1
  have cyc (p q r x : M) (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source)
      (hr : x∈(A.chart r).source) : L q r x ⬝q L p q x=L p r x := by
    unfold L
    rw [actual_spin_chart_constant_gauge_cancels_the_same_middle_quaternion _ _ _ _ _ (unitQ q),
      F.cocycle p q r x hp hq hr]
  have ortho (p : M) : (nativeSpinQMatrix (Q p)).transpose*nativeSpinQMatrix (Q p)=1 := by
    rw [actual_c30r_spin_quaternion_matrix_real_frame,unitQ,one_pow,one_smul]
  have iMat (p : M) : nativeSpinQMatrix (nativeSpinQConj (Q p))*nativeSpinQMatrix (Q p)=1 := by
    rw [←actual_spin_quaternion_real_rotation_composes,
      (actual_native_spin_quaternion_action_unit_inverse (Q p) (unitQ p)).2,actual_native_quaternion_matrix_one]
  have diff (p q : M) :
      let V := (A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source
      ContDiffOn ℝ ∞ (fun y=>(L p q ((A.chart p).symm y)).1) V ∧
        ∀ i,ContDiffOn ℝ ∞ (fun y=>(L p q ((A.chart p).symm y)).2 i) V := by
    intro V
    let T := fun y=>F.lift p q ((A.chart p).symm y)
    have inner := actual_chart_constant_gauge_product_smooth V (fun _=>Q q) T
      contDiffOn_const (fun _=>contDiffOn_const) (F.smoothScalar p q) (F.smoothVector p q)
    exact actual_chart_constant_gauge_product_smooth V (fun y=>Q q ⬝q T y)
      (fun _=>nativeSpinQConj (Q p)) inner.1 inner.2 contDiffOn_const (fun _=>contDiffOn_const)
  refine {
    coframe:=P
    coframeMetric:=?_
    coframeSmooth:=?_
    lift:=L
    unit:=units
    identity:=ident
    reverse:=?_
    cocycle:=cyc
    physical:=?_
    smoothScalar:=fun p q=>(diff p q).1
    smoothVector:=fun p q=>(diff p q).2 }
  · intro p y hy
    change (nativeSpinQMatrix (Q p)*F.coframe p y).transpose*
      (nativeSpinQMatrix (Q p)*F.coframe p y)=A.metric p y
    rw [Matrix.transpose_mul]
    calc
      _=(F.coframe p y).transpose*((nativeSpinQMatrix (Q p)).transpose*nativeSpinQMatrix (Q p))*F.coframe p y := by noncomm_ring
      _=_ := by rw [ortho,Matrix.mul_one,F.coframeMetric p y hy]
  · intro p i j
    change ContDiffOn ℝ ∞ (fun y=>(nativeSpinQMatrix (Q p)*F.coframe p y) i j) (A.chart p).target
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum (fun k _=>contDiffOn_const.mul (F.coframeSmooth p k j))
  · intro p q x hp hq
    exact actual_native_spin_unit_inverse_unique _ _ (units p q x hp hq)
      ((cyc p q p x hp hq hp).trans (ident p x hp))
  · intro p q x hp hq
    let J := actualSpatialTransferMatrix (fderiv ℝ (A.transition p q) (A.chart p x))
    let C := F.coframe p (A.chart p x)
    let D := F.coframe q (A.chart q x)
    let G := nativeSpinQMatrix (Q p)
    let H := nativeSpinQMatrix (Q q)
    let R := nativeSpinQMatrix (F.lift p q x)
    let I := nativeSpinQMatrix (nativeSpinQConj (Q p))
    have pay : I*G=1 := iMat p
    have row : D*J=R*C := F.physical p q x hp hq
    have spin : nativeSpinQMatrix (L p q x)=H*R*I := by
      unfold L actualSpinChartConstantGaugeTransition
      rw [actual_spin_quaternion_real_rotation_composes,actual_spin_quaternion_real_rotation_composes]
    change (H*D)*J=nativeSpinQMatrix (L p q x)*(G*C)
    rw [spin]
    calc
      _=H*(D*J) := by noncomm_ring
      _=(H*R)*C := by rw [row,Matrix.mul_assoc]
      _=(H*R)*(I*G)*C := by rw [pay,Matrix.mul_one]
      _=_ := by noncomm_ring

theorem ActualC30RMarkedSpinLift.actual_constant_gauge_leaves_the_true_unit_marked_chart_and_both_unit_overlap_endpoints_unchanged
    (F : ActualC30RMarkedSpinLift A) (Q : M→NativeSpinQuaternion) (unitQ : ∀p,nativeSpinQNorm (Q p)=1)
    (p q x : M) (a : Q p=actualSpinQOne) (b : Q q=actualSpinQOne) :
    (F.actualChartConstantGauge Q unitQ).coframe p=F.coframe p ∧
      (F.actualChartConstantGauge Q unitQ).lift p q x=F.lift p q x := by
  constructor
  · funext y
    change nativeSpinQMatrix (Q p)*F.coframe p y=_
    rw [a,actual_native_quaternion_matrix_one,Matrix.one_mul]
  · have uc : nativeSpinQConj actualSpinQOne=actualSpinQOne := by
      simp [nativeSpinQConj,actualSpinQOne]
    change actualSpinChartConstantGaugeTransition (Q p) (Q q) (F.lift p q x)=_
    rw [actualSpinChartConstantGaugeTransition,a,b,uc,
      (actual_native_spin_quaternion_unit_identity (F.lift p q x)).1,
      (actual_native_spin_quaternion_unit_identity (F.lift p q x)).2]

def actualSpinCopyFirstAxisHalfTurn : NativeSpinQuaternion := (0,![1,0,0])

theorem actual_spin_the_copy_first_axis_half_turn_is_a_true_unit_quaternion :
    nativeSpinQNorm actualSpinCopyFirstAxisHalfTurn=1 := by
  norm_num [actualSpinCopyFirstAxisHalfTurn,nativeSpinQNorm,dot]

theorem actual_spin_the_copy_first_axis_half_turn_corrects_the_full_coframe_negation_to_the_native_single_axis_sign
    (s : ℝ) (h : SpinRealMatrix) :
    nativeSpinQMatrix actualSpinCopyFirstAxisHalfTurn * (-(actualPhysicalOrientedSpinCoframe s h)) =
      actualPhysicalOrientedSpinCoframe (-s) h := by
  let Q : SpinRealMatrix := Matrix.diagonal (![1,-1,-1] : Ix3→ℝ)
  have rot : nativeSpinQMatrix actualSpinCopyFirstAxisHalfTurn=Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q,actualSpinCopyFirstAxisHalfTurn,nativeSpinQMatrix,nativeSpinQRotate,cross3,dot,Matrix.one_apply,Matrix.vecHead,Matrix.vecTail]
  have sign : -(Q*actualSpinFrameOrientation s)=actualSpinFrameOrientation (-s) := by
    unfold Q actualSpinFrameOrientation
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.neg_apply]
  rw [rot,actualPhysicalOrientedSpinCoframe,actualPhysicalOrientedSpinCoframe,←sign]
  noncomm_ring

theorem actual_spin_the_two_real_halves_and_their_same_seam_have_native_canonical_coframes_after_one_constant_copy_spin_rotation
    (F : ActualC30RMarkedSpinLift A) (U : Set M) (ρ : M≃ₜ M)
    (inv : ∀x,ρ (ρ x)=x) (sep : ∀x∈U,ρ x∉U) (μ : U→ℝ) (u : ∀p,μ p=1 ∨ μ p= -1)
    (original : ∀p:U,F.coframe p.val=ᶠ[𝓝 (A.chart p.val p.val)]
      fun y=>actualPhysicalOrientedSpinCoframe (μ p) (A.metric p.val y))
    (copy : ∀p:U,F.coframe (ρ p.val)=ᶠ[𝓝 (A.chart (ρ p.val) (ρ p.val))]
      fun y=> -(actualPhysicalOrientedSpinCoframe (μ p) (A.metric (ρ p.val) y)))
    (seam : ∀x,x∉U→ρ x∉U→∃σ:ℝ,(σ=1 ∨ σ= -1) ∧
      F.coframe x=ᶠ[𝓝 (A.chart x x)] fun y=>actualPhysicalOrientedSpinCoframe σ (A.metric x y)) :
    ∃ (S : ActualC30RMarkedSpinLift A) (mark : M→ℝ),
      (∀x,mark x=1 ∨ mark x= -1) ∧
      (∀x,S.coframe x=ᶠ[𝓝 (A.chart x x)] fun y=>actualPhysicalOrientedSpinCoframe (mark x) (A.metric x y)) ∧
      (∀p:U,S.coframe p.val=F.coframe p.val ∧ mark p.val=μ p) ∧
      (∀p q:U,∀x,S.lift p.val q.val x=F.lift p.val q.val x) ∧
      (∀p:U,mark (ρ p.val)= -μ p) ∧
      ∀x,x∉U→ρ x∉U→S.coframe x=F.coframe x := by
  classical
  let Q : M→NativeSpinQuaternion := fun x=>if ρ x∈U then actualSpinCopyFirstAxisHalfTurn else actualSpinQOne
  have uq (x : M) : nativeSpinQNorm (Q x)=1 := by
    by_cases h : ρ x∈U
    · simpa only [Q,if_pos h] using actual_spin_the_copy_first_axis_half_turn_is_a_true_unit_quaternion
    · simp [Q,if_neg h,actualSpinQOne,nativeSpinQNorm,dot]
  let S := F.actualChartConstantGauge Q uq
  let m : M→ℝ := fun x=>if hx:x∈U then μ ⟨x,hx⟩ else
    if hn:ρ x∈U then -(μ ⟨ρ x,hn⟩) else Classical.choose (seam x hx hn)
  have keep (x : M) (hx : ρ x∉U) : S.coframe x=F.coframe x :=
    (F.actual_constant_gauge_leaves_the_true_unit_marked_chart_and_both_unit_overlap_endpoints_unchanged
      Q uq x x x (if_neg hx) (if_neg hx)).1
  have originalMark (p : U) : m p.val=μ p := by simp only [m,dite_eq_left p.property]
  have copyMark (p : U) : m (ρ p.val)= -μ p := by
    have back : ρ (ρ p.val)∈U := by
      rw [inv p.val]
      exact p.property
    have read : (⟨ρ (ρ p.val),back⟩ : U)=p := Subtype.ext (inv p.val)
    simp only [m,dite_eq_right (sep p.val p.property),dite_eq_left back,read]
  refine ⟨S,m,?_,?_,fun p=>⟨keep p.val (sep p.val p.property),originalMark p⟩,?_,copyMark,
    fun x _ h=>keep x h⟩
  · intro x
    by_cases hx : x∈U
    · simp only [m,dite_eq_left hx]
      exact u ⟨x,hx⟩
    · by_cases hn : ρ x∈U
      · rcases u ⟨ρ x,hn⟩ with p|p
        · exact Or.inr (by simp only [m,dite_eq_right hx,dite_eq_left hn,p])
        · exact Or.inl (by simp only [m,dite_eq_right hx,dite_eq_left hn,p,neg_neg])
      · simp only [m,dite_eq_right hx,dite_eq_right hn]
        exact (Classical.choose_spec (seam x hx hn)).1
  · intro x
    by_cases hx : x∈U
    · rw [keep x (sep x hx),show m x=μ ⟨x,hx⟩ from originalMark ⟨x,hx⟩]
      exact original ⟨x,hx⟩
    · by_cases hn : ρ x∈U
      · have H := copy (⟨ρ x,hn⟩ : U)
        change F.coframe (ρ (ρ x))=ᶠ[𝓝 (A.chart (ρ (ρ x)) (ρ (ρ x)))]
          fun y=> -(actualPhysicalOrientedSpinCoframe (μ ⟨ρ x,hn⟩) (A.metric (ρ (ρ x)) y)) at H
        rw [inv x] at H
        rw [show m x= -(μ ⟨ρ x,hn⟩) from by simp only [m,dite_eq_right hx,dite_eq_left hn]]
        filter_upwards [H] with y hy
        change nativeSpinQMatrix (Q x)*F.coframe x y=_
        rw [show Q x=actualSpinCopyFirstAxisHalfTurn from if_pos hn,hy]
        exact actual_spin_the_copy_first_axis_half_turn_corrects_the_full_coframe_negation_to_the_native_single_axis_sign _ _
      · rw [keep x hn]
        simp only [m,dite_eq_right hx,dite_eq_right hn]
        exact (Classical.choose_spec (seam x hx hn)).2
  · intro p q x
    exact (F.actual_constant_gauge_leaves_the_true_unit_marked_chart_and_both_unit_overlap_endpoints_unchanged
      Q uq p.val q.val x (if_neg (sep p.val p.property)) (if_neg (sep q.val q.property))).2

#print axioms ActualC30RMarkedSpinLift.actualChartConstantGauge
#print axioms ActualC30RMarkedSpinLift.actual_constant_gauge_leaves_the_true_unit_marked_chart_and_both_unit_overlap_endpoints_unchanged
#print axioms actual_spin_the_copy_first_axis_half_turn_is_a_true_unit_quaternion
#print axioms actual_spin_the_copy_first_axis_half_turn_corrects_the_full_coframe_negation_to_the_native_single_axis_sign
#print axioms actual_spin_the_two_real_halves_and_their_same_seam_have_native_canonical_coframes_after_one_constant_copy_spin_rotation
end
end EMClassification.Tod3.SpinClifford
