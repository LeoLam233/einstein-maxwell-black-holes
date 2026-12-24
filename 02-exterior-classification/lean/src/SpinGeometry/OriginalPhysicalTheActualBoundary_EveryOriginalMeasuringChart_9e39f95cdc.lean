import C30RSeatSpin.OriginalPhysicalTheSameDistinctAngularCutAndItsActualBoundaryFramesProduceOneOriginalSpinLiftAndUncutADMFrame

/-! Stable framing from the actual boundary collar columns. The same
ordered three physical reference velocities need not be orthonormal.
The signed old metric frames measure them in every chart. Cholesky
orthogonalization and correction by its own determinant are equivariant
under the true old SO(3) transitions. No separate global rotation
book on the boundary, and no large old chart containing it, is assumed. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Tod4 SpinClifford PairedGeometry RestHarmonic SpatialChartCovariance
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

private def collarNativePreFrame (r : SpinRealMatrix) : SpinRealMatrix :=
  r * actualSpinFrame (r.transpose*r)

def actualOriginalBoundaryNormalizedColumns (r : SpinRealMatrix) : SpinRealMatrix :=
  collarNativePreFrame r * actualSpinFrameOrientation (collarNativePreFrame r).det

private theorem physicalColumnGramSymm (r : SpinRealMatrix) :
    ∀ i j,(r.transpose*r) i j=(r.transpose*r) j i := by
  intro i j
  exact congrFun (congrFun (by rw [Matrix.transpose_mul,Matrix.transpose_transpose] :
    (r.transpose*r).transpose=r.transpose*r) j) i

private theorem physicalColumnGramPos (r : SpinRealMatrix) (h : r.det≠0) :
    ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (r.transpose*r) v := by
  intro v hv
  have m : r.mulVec v≠0 := by
    intro zr
    have w := congrArg (fun x=>r⁻¹.mulVec x) zr
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mulVec,Matrix.mulVec_zero] at w
    exact hv w
  have N : ∃ i : Ix3,(r.mulVec v) i≠0 := by
    by_contra h
    push Not at h
    exact m (funext h)
  have e : spinPhysicalQuadratic (r.transpose*r) v=∑ i : Ix3,((r.mulVec v) i)^2 := by
    simp only [spinPhysicalQuadratic, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]
    ring
  rw [e]
  rcases N with ⟨i,hi⟩
  exact Finset.sum_pos' (fun j _=>sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem actual_original_boundary_columns_normalize_in_their_own_positive_physical_hand
    (r : SpinRealMatrix) (h : r.det≠0) :
    let F := actualOriginalBoundaryNormalizedColumns r
    F.transpose*F=1 ∧ F.det=1 := by
  let g := r.transpose*r
  let V := actualSpinFrame g
  let U := collarNativePreFrame r
  have u : U.transpose*U=1 := by
    change (r*V).transpose*(r*V)=1
    rw [Matrix.transpose_mul]
    calc
      _=V.transpose*g*V := by dsimp only [g]; simp only [Matrix.mul_assoc]
      _=1 := (actual_spin_dual_frame_reads_metric g (physicalColumnGramSymm r) (physicalColumnGramPos r h)).2
  have d : U.det*U.det=1 := by
    have e := congrArg Matrix.det u
    simpa only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] using e
  let J := actualSpinFrameOrientation U.det
  have hh := actual_spin_orientation_diagonal_exact U.det d
  change (U*J).transpose*(U*J)=1 ∧ (U*J).det=1
  constructor
  · have ht : J.transpose=J := hh.1
    rw [Matrix.transpose_mul,ht]
    calc
      _=J*(U.transpose*U)*J := by simp only [Matrix.mul_assoc]
      _=1 := by rw [u,Matrix.mul_one,hh.2.1]
  · rw [Matrix.det_mul,hh.2.2,d]

theorem actual_original_boundary_column_normalization_reads_the_same_true_rotation_on_overlaps
    (R T : SpinRealMatrix) (ortho : R.transpose*R=1) (d : R.det=1) :
    actualOriginalBoundaryNormalizedColumns (R*T)=R*actualOriginalBoundaryNormalizedColumns T := by
  have h : (R*T).transpose*(R*T)=T.transpose*T := by
    calc
      _=T.transpose*(R.transpose*R)*T := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _=_ := by rw [ortho,Matrix.mul_one]
  have u : collarNativePreFrame (R*T)=R*collarNativePreFrame T := by
    simp only [collarNativePreFrame,h,Matrix.mul_assoc]
  simp only [actualOriginalBoundaryNormalizedColumns,u,Matrix.det_mul,d,one_mul,Matrix.mul_assoc]

private theorem dualNativeFrameContinuous
    {Z : Type*} [TopologicalSpace Z] (g : Z→SpinRealMatrix) (c : Continuous g)
    (sym : ∀ x i j,g x i j=g x j i)
    (pos : ∀ (x : Z) (v : Tangent),v≠0→0<spinPhysicalQuadratic (g x) v) :
    Continuous (fun x=>actualSpinFrame (g x)) := by
  have Q (x : Z) := actual_spin_cholesky_coefficients (g x) (sym x) (pos x)
  have p (x : Z) : cholP (g x)≠0 := (Real.sqrt_pos.2 (Q x).1).ne'
  have s (x : Z) : cholS (g x)≠0 := (Real.sqrt_pos.2 (Q x).2.1).ne'
  have w (x : Z) : cholW (g x)≠0 := (Real.sqrt_pos.2 (Q x).2.2.1).ne'
  have P : Continuous (fun x=>cholP (g x)) := Real.continuous_sqrt.comp (c.matrix_elem 0 0)
  have R : Continuous (fun x=>cholR (g x)) := (c.matrix_elem 0 2).div P p
  have B : Continuous (fun x=>cholQ (g x)) := (c.matrix_elem 0 1).div P p
  have S : Continuous (fun x=>cholS (g x)) :=
    Real.continuous_sqrt.comp ((c.matrix_elem 1 1).sub (B.pow 2))
  have U : Continuous (fun x=>cholU (g x)) := ((c.matrix_elem 1 2).sub (B.mul R)).div S s
  have W : Continuous (fun x=>cholW (g x)) :=
    Real.continuous_sqrt.comp (((c.matrix_elem 2 2).sub (R.pow 2)).sub (U.pow 2))
  have ps (x : Z) : cholP (g x)*cholS (g x)≠0 := mul_ne_zero (p x) (s x)
  have sw (x : Z) : cholS (g x)*cholW (g x)≠0 := mul_ne_zero (s x) (w x)
  have psw (x : Z) : cholP (g x)*cholS (g x)*cholW (g x)≠0 := mul_ne_zero (ps x) (w x)
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    first
    | exact P.inv₀ p
    | exact S.inv₀ s
    | exact W.inv₀ w
    | exact B.neg.div (P.mul S) ps
    | exact ((B.mul U).sub (R.mul S)).div ((P.mul S).mul W) psw
    | exact U.neg.div (S.mul W) sw
    | exact continuous_const

private theorem actualOriginalBoundaryNormalizedColumnsContinuous
    {Z : Type*} [TopologicalSpace Z] (r : Z→SpinRealMatrix) (cont : Continuous r)
    (unit : ∀ x,(r x).det≠0) :
    Continuous (fun x=>actualOriginalBoundaryNormalizedColumns (r x)) := by
  let G (x : Z) := (r x).transpose*r x
  have cG : Continuous G := cont.matrix_transpose.matrix_mul cont
  have N := dualNativeFrameContinuous G cG
    (fun x=>physicalColumnGramSymm (r x)) (fun x=>physicalColumnGramPos (r x) (unit x))
  have P : Continuous (fun x=>collarNativePreFrame (r x)) := cont.matrix_mul N
  have J : Continuous (fun x=>actualSpinFrameOrientation (collarNativePreFrame (r x)).det) := by
    unfold actualSpinFrameOrientation
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    by_cases hi : i=0
    · simpa only [hi,ite_true] using P.matrix_det
    · simp only [hi,ite_false]
      exact continuous_const
  exact P.matrix_mul J

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
variable {A : ActualSpatialMetricAtlas X} {o : RestActualSpatialClosedOrientedTwo A}

theorem the_true_stable_boundary_velocities_in_the_same_original_frames_pay_one_coherent_positive_orthonormal_boundary_frame
    (f : C(Z,X)) (v : X→Z→SpinRealMatrix)
    (c : ∀p,ContinuousOn (v p) (f ⁻¹' (A.chart p).source))
    (rank : ∀p x,f x∈(A.chart p).source→(v p x).det≠0)
    (coh : ∀p q x,f x∈(A.chart p).source→f x∈(A.chart q).source→
      v q x=A.signedSpinRotation o p q (A.chart p (f x))*v p x)
    (unit : ∀p y,y∈(A.chart p).target → o.sign p y*o.sign p y=1)
    (sym : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) :
    ∃ L : X→Z→SpinRealMatrix,
      (∀p,ContinuousOn (L p) (f ⁻¹' (A.chart p).source)) ∧
      (∀p x,f x∈(A.chart p).source→(L p x).transpose*L p x=1) ∧
      (∀p x,f x∈(A.chart p).source→(L p x).det=1) ∧
      ∀p q x,f x∈(A.chart p).source→f x∈(A.chart q).source→
        L q x=A.signedSpinRotation o p q (A.chart p (f x))*L p x := by
  let L (p : X) (x : Z) := actualOriginalBoundaryNormalizedColumns (v p x)
  refine ⟨L,?_,?_,?_,?_⟩
  · intro p
    let S := f ⁻¹' (A.chart p).source
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact actualOriginalBoundaryNormalizedColumnsContinuous (fun x : S=>v p x.val)
      (continuousOn_iff_continuous_domRestrict.mp (c p)) (fun x=>rank p x.val x.property)
  · intro p x hx
    exact (actual_original_boundary_columns_normalize_in_their_own_positive_physical_hand (v p x) (rank p x hx)).1
  · intro p x hx
    exact (actual_original_boundary_columns_normalize_in_their_own_positive_physical_hand (v p x) (rank p x hx)).2
  · intro p q x hp hq
    have h := A.signed_spin_rotation_is_actual_unit_and_reverse_on_the_same_physical_overlap o unit sym pos hp hq
    change actualOriginalBoundaryNormalizedColumns (v q x)=
      A.signedSpinRotation o p q (A.chart p (f x))*actualOriginalBoundaryNormalizedColumns (v p x)
    rw [coh p q x hp hq]
    exact actual_original_boundary_column_normalization_reads_the_same_true_rotation_on_overlaps _ _ h.1 h.2.1

section
variable [T2Space X] [LocallyCompactSpace X] [ChartedSpace SpaceModel X] [SimplyConnectedSpace X]
variable {Ix : Type*} {Y : Ix→Type*} [∀i,TopologicalSpace (Y i)]

theorem the_same_original_cut_and_its_actual_regular_boundary_columns_pay_the_whole_native_spin_and_original_ADM_frame
    (C₀ : ∀i,ActualTopologicalProductCollar X (Y i)) (b : Ix→ℝ)
    (hb : ∀i,(C₀ i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C₀ i).U : Set X) ((C₀ j).U : Set X))) (J : Finset Ix)
    (compact : IsCompact (originalDistinctAngularEndCut C₀ b J))
    (connected : ∀p,SimplyConnectedSpace (A.chart p).source)
    (unit : ∀p y,y∈(A.chart p).target → o.sign p y*o.sign p y=1)
    (sym : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (diff : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (ADMpoint : X) :
    let B := actualDistinctOriginalCutBoundary C₀ b J
    let f : C(B,X) := ⟨fun x=>x.val.val,continuous_subtype_val.comp continuous_subtype_val⟩
    (v : X→B→SpinRealMatrix) →
    (∀p,ContinuousOn (v p) (f ⁻¹' (A.chart p).source)) →
    (∀p x,f x∈(A.chart p).source→(v p x).det≠0) →
    (∀p q x,f x∈(A.chart p).source→f x∈(A.chart q).source→
      v q x=A.signedSpinRotation o p q (A.chart p (f x))*v p x) →
    ∃ S : ActualC30RMarkedSpinLift A,
      (∀p y,S.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y)) ∧
      Nonempty (ActualGenuineWholeTailSpinFrame S (A.chart ADMpoint)) := by
  intro B f v c rank coh
  obtain ⟨L,lc,orth,det,glue⟩ :=
    the_true_stable_boundary_velocities_in_the_same_original_frames_pay_one_coherent_positive_orthonormal_boundary_frame
      f v c rank coh unit sym pos
  exact the_same_real_compact_cut_and_its_unreplaced_stable_boundary_frames_supply_the_original_smooth_marked_spin_lift_and_whole_ADM_frame
    C₀ b hb sep J compact connected unit sym pos diff ADMpoint L lc orth det glue
end

#print axioms the_same_original_cut_and_its_actual_regular_boundary_columns_pay_the_whole_native_spin_and_original_ADM_frame

#print axioms the_true_stable_boundary_velocities_in_the_same_original_frames_pay_one_coherent_positive_orthonormal_boundary_frame
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
