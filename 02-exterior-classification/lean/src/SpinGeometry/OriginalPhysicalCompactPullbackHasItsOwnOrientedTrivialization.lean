import C30RSeatSpin.OriginalPhysicalAtlasOverACompactPullbackHasItsOwnFiniteFrames
import C30RSeatSpin.OriginalPhysicalFrameTransitionsBuildTheirPullbackProjection
import C30RSeatSpin.OriginalPhysicalPullbackFiniteTransportOfOneFrame

/-! A compact contractible parameter (in particular one of the ordinary
singular parameter simplices) has one continuous oriented orthonormal
frame of the original metric over any continuous physical map. The
construction keeps the same original rotations and determines a single
frame in all physical charts. It does not presume a framing of the
whole manifold. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry RestHarmonic SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {X M : Type*} [PseudoMetricSpace X] [CompactSpace X] [TopologicalSpace M]

omit [CompactSpace X] in
private theorem continuous_cholesky_dual_of_the_same_positive_three_gram
    (h : X→SpinRealMatrix) (hC : Continuous h) (sym : ∀ x i j,h x i j=h x j i)
    (pos : ∀ x (v : Tangent),v≠0→0<spinPhysicalQuadratic (h x) v) :
    Continuous (fun x=>actualSpinFrame (h x)) := by
  have c (i j : Fin 3) : Continuous (fun x=>h x i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hC)
  have Q (x : X) := actual_spin_cholesky_coefficients (h x) (sym x) (pos x)
  have p (x : X) : cholP (h x)≠0 := (Real.sqrt_pos.2 (Q x).1).ne'
  have s (x : X) : cholS (h x)≠0 := (Real.sqrt_pos.2 (Q x).2.1).ne'
  have w (x : X) : cholW (h x)≠0 := (Real.sqrt_pos.2 (Q x).2.2.1).ne'
  have P : Continuous (fun x=>cholP (h x)) := Real.continuous_sqrt.comp (c 0 0)
  have R : Continuous (fun x=>cholR (h x)) := (c 0 2).div P p
  have B : Continuous (fun x=>cholQ (h x)) := (c 0 1).div P p
  have S : Continuous (fun x=>cholS (h x)) := Real.continuous_sqrt.comp ((c 1 1).sub (B.pow 2))
  have U : Continuous (fun x=>cholU (h x)) := ((c 1 2).sub (B.mul R)).div S s
  have W : Continuous (fun x=>cholW (h x)) :=
    Real.continuous_sqrt.comp (((c 2 2).sub (R.pow 2)).sub (U.pow 2))
  have ps (x : X) : cholP (h x)*cholS (h x)≠0 := mul_ne_zero (p x) (s x)
  have sw (x : X) : cholS (h x)*cholW (h x)≠0 := mul_ne_zero (s x) (w x)
  have psw (x : X) : cholP (h x)*cholS (h x)*cholW (h x)≠0 := mul_ne_zero (ps x) (w x)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;>
    first | exact P.inv₀ p | exact B.neg.div (P.mul S) ps |
      exact ((B.mul U).sub (R.mul S)).div ((P.mul S).mul W) psw |
      exact S.inv₀ s | exact U.neg.div (S.mul W) sw | exact W.inv₀ w | exact continuous_const

variable (A : ActualSpatialMetricAtlas M) (o : RestActualSpatialClosedOrientedTwo A)

/-- A single pulled-back frame, represented in the *original* signed
orthonormal coframe in every original chart, including charts not in the
finite subcover used to construct it. -/
structure ActualContinuousOriginalPulledBackFrame (f : C(X,M)) where
  mat : M→X→SpinRealMatrix
  continuous : ∀p,ContinuousOn (mat p) (f ⁻¹' (A.chart p).source)
  orthogonal : ∀p x,f x∈(A.chart p).source→(mat p x).transpose*mat p x=1
  positive_det : ∀p x,f x∈(A.chart p).source→(mat p x).det=1
  same_frame : ∀p q x,f x∈(A.chart p).source→f x∈(A.chart q).source→
    mat q x=A.signedSpinRotation o p q (A.chart p (f x))*mat p x

private theorem physical_quadratic_of_squared_real_frame (B : SpinRealMatrix) (z : Tangent) :
    spinPhysicalQuadratic (B.transpose*B) z =
      ∑ i : Fin 3,(B.mulVec z i)^2 := by
  simp only [spinPhysicalQuadratic,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem one_original_physical_atlas_owns_a_single_continuous_oriented_orthonormal_frame_over_each_compact_contraction
    (f : C(X,M)) (x₀ : X)
    (c : C(unitInterval×X,X)) (c₀ : ∀x,c (0,x)=x₀) (c₁ : ∀x,c (1,x)=x)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q)
      ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source)) :
    Nonempty (ActualContinuousOriginalPulledBackFrame A o f) := by
  classical
  obtain ⟨J,w,wn,sum,owns⟩ := the_actual_compact_parameter_has_a_finite_original_chart_partition_with_exact_positive_ownership A f
  let R (p q : M) (x : X) := A.signedSpinRotation o q p (A.chart q (f x))
  let good (p : M) (x : X) := f x∈(A.chart p).source
  let r (i j : J) (x : X) := R i.val j.val x
  have ortho (x : X) (p q : M) (hp : good p x) (hq : good q x) :
      (R p q x).transpose*R p q x=1 ∧ (R p q x).det=1 ∧ (R p q x).transpose=R q p x :=
    A.signed_spin_rotation_is_actual_unit_and_reverse_on_the_same_physical_overlap o unit sym pos hq hp
  have comp (x : X) (p q l : M) (hp : good p x) (hq : good q x) (hl : good l x) :
      R p q x*R q l x=R p l x :=
    A.signed_spin_rotation_has_actual_three_chart_composition o unit sym pos hl hq hp
  have RC (p q : M) :
      ContinuousOn (R p q) {x | good p x ∧ good q x} := by
    apply (A.signed_spin_rotation_continuous_on_its_actual_pair_of_spatial_chart_sources o unit sym pos diff q p).comp
      f.continuous.continuousOn
    exact fun _ hx=>⟨hx.2,hx.1⟩
  have rO (x : X) (i j : J) (hi : w i x≠0) (hj : w j x≠0) :
      (r i j x).transpose*r i j x=1 :=
    (ortho x i.val j.val ((owns x i).mp hi) ((owns x j).mp hj)).1
  have rT (x : X) (i j : J) (hi : w i x≠0) (hj : w j x≠0) :
      (r i j x).transpose=r j i x :=
    (ortho x i.val j.val ((owns x i).mp hi) ((owns x j).mp hj)).2.2
  have rC (x : X) (i j l : J) (hi : w i x≠0) (hj : w j x≠0) (hl : w l x≠0) :
      r i j x*r j l x=r i l x :=
    comp x _ _ _ ((owns x i).mp hi) ((owns x j).mp hj) ((owns x l).mp hl)
  have rc (i j : J) : ContinuousOn (r i j) {x | w i x≠0 ∧ w j x≠0} :=
    (RC _ _).mono (fun x h=>⟨(owns x i).mp h.1,(owns x j).mp h.2⟩)
  let ww (i : J) (x : X) := w i x
  let L (i : J) (x : X) := physicalFrameBlockEmbed ww r i x
  obtain ⟨P,readP,pid⟩ := actual_physical_overlap_cocycle_builds_its_continuous_idempotent_operator_without_any_global_frame
    ww r (fun i=>(w i).continuous) rc sum rO rT rC
  have same (x : X) (i : J) (hi : w i x≠0) :
      L i x*(L i x).transpose=physicalFrameBlockProjector ww r x :=
    physical_frame_block_projection_factorizes_using_the_same_chosen_actual_local_frame
      ww r x i hi (rT x) (rC x)
  have isom (x : X) (i : J) (hi : w i x≠0) : (L i x).transpose*L i x=1 :=
    physical_frame_block_embed_is_isometric_on_the_actual_named_coordinates ww r x i hi (sum x) (rO x)
  have hn (x : X) : ∃ i,w i x≠0 := by
    by_contra h
    have at0 (i : J) : w i x=0 := not_ne_iff.mp (fun hx=>h ⟨i,hx⟩)
    have ee := sum x
    simp [at0] at ee
  let owner (x : X) := (hn x).choose
  have owed (x : X) : w (owner x) x≠0 := (hn x).choose_spec
  have owned (x : X) : good (owner x).val x := (owns x _).mp (owed x)
  let K₀ := L (owner x₀) x₀
  have K₀₁ : K₀.transpose*K₀=1 := isom x₀ (owner x₀) (owed x₀)
  let v₀ (j : Fin 3) := K₀.mulVec (Pi.single j 1)
  have adj_inv : Function.LeftInverse K₀.transpose.mulVec K₀.mulVec := by
    intro u
    rw [Matrix.mulVec_mulVec,K₀₁,Matrix.one_mulVec]
  have baseV : LinearIndependent ℝ v₀ := by
    have B : LinearIndependent ℝ (fun j : Fin 3=>Pi.single j (1:ℝ)) := by
      apply Fintype.linearIndependent_iff.mpr
      intro z hz i
      have h := congrFun hz i
      change (∑ j : Fin 3,z j * (Pi.single j (1:ℝ) : Fin 3→ℝ) i)=0 at h
      simpa only [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h
    exact B.map' K₀.mulVecLin (LinearMap.ker_eq_bot.mpr adj_inv.injective)
  let P' : C(unitInterval×X,((J×Fin 3)→ℝ)→L[ℝ]((J×Fin 3)→ℝ)) :=
    P.comp c
  have Pid (a : unitInterval×X) (v : J×Fin 3→ℝ) : P' a (P' a v) = P' a v := pid (c a) v
  have start (x : X) (i : Fin 3) : P' (0,x) (v₀ i)=v₀ i := by
    change P (c (0,x)) (v₀ i)=v₀ i
    rw [c₀,readP,←same x₀ _ (owed x₀),←Matrix.mulVec_mulVec]
    change K₀.mulVec (K₀.transpose.mulVec (K₀.mulVec (Pi.single i 1)))=v₀ i
    rw [adj_inv]
  obtain ⟨v,hv⟩ := one_continuous_projection_homotopy_transports_one_true_frame_over_the_entire_compact_parameter
    P' Pid v₀ baseV start
  let V (x : X) : Matrix (J×Fin 3) (Fin 3) ℝ := fun a i=>v i x a
  have VC : Continuous V := continuous_pi (fun a=>continuous_pi (fun i=> (continuous_apply a).comp (v i).continuous))
  have fix (x : X) (i : Fin 3) : P x (v i x)=v i x := by
    have k := (hv x).2 i
    change P (c (1,x)) (v i x)=v i x at k
    rwa [c₁] at k
  have fixMat (x : X) : physicalFrameBlockProjector ww r x*V x=V x := by
    ext a i
    have equal := congrFun (fix x i) a
    rw [readP] at equal
    exact equal
  let D (i : J) (x : X) := (L i x).transpose*V x
  have put (x : X) (i : J) (hi : w i x≠0) : L i x*D i x=V x := by
    change L i x*((L i x).transpose*V x)=V x
    rw [←Matrix.mul_assoc,same x i hi,fixMat]
  have cross_embed (x : X) (i j : J) (hi : w i x≠0) (hj : w j x≠0) :
      L i x*r i j x=L j x := by
    ext a b
    rw [Matrix.mul_apply]
    change (∑ c : Fin 3,(w a.1 x*r a.1 i x a.2 c)*r i j x c b)=w a.1 x*r a.1 j x a.2 b
    by_cases ha : w a.1 x=0
    · simp only [ha,zero_mul,Finset.sum_const_zero]
    · have h := congrArg (fun F : SpinRealMatrix=>F a.2 b) (rC x a.1 i j ha hi hj)
      change (r a.1 i x*r i j x) a.2 b=r a.1 j x a.2 b at h
      rw [Matrix.mul_apply] at h
      rw [←h,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
  have coords (x : X) (i j : J) (hi : w i x≠0) (hj : w j x≠0) : D i x=r i j x*D j x := by
    calc
      D i x = (L i x).transpose*(L j x*D j x) := by rw [put x j hj]
      _ = ((L i x).transpose*L i x)*(r i j x*D j x) := by
        rw [←cross_embed x i j hi hj, Matrix.mul_assoc (L i x) (r i j x) (D j x),
          Matrix.mul_assoc (L i x).transpose (L i x) (r i j x*D j x)]
      _ = r i j x*D j x := by rw [isom x i hi,Matrix.one_mul]
  have self (x : X) (i : J) (hi : w i x≠0) : r i i x=1 := by
    calc
      r i i x=((r i i x).transpose*r i i x)*r i i x := by rw [rO x i i hi hi,Matrix.one_mul]
      _=(r i i x).transpose*(r i i x*r i i x) := Matrix.mul_assoc _ _ _
      _=1 := by rw [rC x i i i hi hi hi,rO x i i hi hi]
  have rowD (x : X) (i : J) (hi : w i x≠0) (a b : Fin 3) :
      D i x a b=V x (i,a) b / w i x := by
    have h := congrArg (fun B : Matrix (J×Fin 3) (Fin 3) ℝ=>B (i,a) b) (put x i hi)
    change (L i x*D i x) (i,a) b=V x (i,a) b at h
    rw [Matrix.mul_apply] at h
    change (∑ j : Fin 3,(w i x*r i i x a j)*D i x j b)=V x (i,a) b at h
    simp only [self x i hi,Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true] at h
    apply (eq_div_iff hi).mpr
    rw [mul_comm]
    exact h
  have dc (i : J) : ContinuousOn (D i) {x | w i x≠0} := by
    apply continuousOn_pi.mpr
    intro a
    apply continuousOn_pi.mpr
    intro b
    apply ContinuousOn.congr
      ((((continuous_apply b).comp ((continuous_apply (i,a)).comp VC)).continuousOn).div
        (w i).continuous.continuousOn (fun _ h=>h))
    exact fun x hx=>rowD x i hx a b
  let B (p : M) (x : X) := R p (owner x).val x*D (owner x) x
  have concretely (p : M) (x : X) (hp : good p x) (i : J) (hi : w i x≠0) :
      B p x=R p i.val x*D i x := by
    change R p (owner x).val x*D (owner x) x=_
    rw [coords x (owner x) i (owed x) hi,←Matrix.mul_assoc]
    rw [comp x p (owner x).val i.val hp (owned x) ((owns x i).mp hi)]
  have Bc (p : M) : ContinuousOn (B p) (f ⁻¹' (A.chart p).source) := by
    intro x hx
    let i := owner x
    let U := (f ⁻¹' (A.chart p).source)∩{y | w i y≠0}
    have Uo : IsOpen U := ((A.chart p).open_source.preimage f.continuous).inter
      (isOpen_ne_fun (w i).continuous continuous_const)
    have H : x∈U := ⟨hx,owed x⟩
    have c₁ : ContinuousOn (R p i.val) U :=
      (RC p i.val).mono (fun z hz=>⟨hz.1,(owns z i).mp hz.2⟩)
    have c₂ : ContinuousOn (D i) U := (dc i).mono fun _ hz=>hz.2
    have c₃ := (c₁.mul c₂).continuousAt (Uo.mem_nhds H)
    exact (c₃.congr_of_eventuallyEq ((Uo.eventually_mem H).mono (fun y h=>concretely p y h.1 i h.2))).continuousWithinAt
  have Bsame (p q : M) (x : X) (hp : good p x) (hq : good q x) :
      B q x=R q p x*B p x := by
    change R q (owner x).val x*D (owner x) x=R q p x*(R p (owner x).val x*D (owner x) x)
    calc
      _ = (R q p x*R p (owner x).val x)*D (owner x) x := by
        rw [comp x q p (owner x).val hq hp (owned x)]
      _ = _ := Matrix.mul_assoc _ _ _
  have Vzero (x : X) (z : Tangent) (h : (V x).mulVec z=0) : z=0 := by
    have zero : (∑ i : Fin 3,z i • (fun j=>v i x j))=0 := by
      funext a
      have k := congrFun h a
      change (∑ i,z i * v i x a)=0
      simpa [V,Matrix.mulVec,dotProduct,mul_comm] using k
    funext i
    exact Fintype.linearIndependent_iff.mp (hv x).1 z zero i
  have Dzero (x : X) (i : J) (hi : w i x≠0) (z : Tangent) (h : (D i x).mulVec z=0) : z=0 := by
    apply Vzero x
    rw [←put x i hi,←Matrix.mulVec_mulVec,h,Matrix.mulVec_zero]
  have Bzero (p : M) (x : X) (hp : good p x) (z : Tangent) (h : (B p x).mulVec z=0) : z=0 := by
    apply Dzero x _ (owed x)
    have h' : (R p (owner x).val x).mulVec ((D (owner x) x).mulVec z)=0 :=
      by simpa only [B,Matrix.mulVec_mulVec] using h
    have q := congrArg (R p (owner x).val x).transpose.mulVec h'
    rw [Matrix.mulVec_mulVec,(ortho x p (owner x).val hp (owned x)).1,Matrix.one_mulVec,Matrix.mulVec_zero] at q
    exact q
  let G (x : X) := (B (f x) x).transpose*(B (f x) x)
  have Gread (p : M) (x : X) (hp : good p x) : G x=(B p x).transpose*B p x := by
    have hq : good (f x) x := A.memSource (f x)
    change (B (f x) x).transpose*(B (f x) x)=_
    rw [Bsame p (f x) x hp hq,Matrix.transpose_mul,Matrix.mul_assoc,
      ←Matrix.mul_assoc (R (f x) p x).transpose,(ortho x (f x) p hq hp).1,Matrix.one_mul]
  have Gc : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let p := f x
    have Uo : IsOpen (f ⁻¹' (A.chart p).source) := (A.chart p).open_source.preimage f.continuous
    have hx : x∈f ⁻¹' (A.chart p).source := A.memSource (f x)
    have bc := (Bc p x hx).continuousAt (Uo.mem_nhds hx)
    have tr : Continuous (fun F : SpinRealMatrix=>F.transpose) :=
      continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
    exact ((tr.continuousAt.comp bc).mul bc).congr_of_eventuallyEq
      ((Uo.eventually_mem hx).mono (fun y hy=>Gread p y hy))
  have Gsym (x : X) (i j : Fin 3) : G x i j=G x j i := by
    change ((B (f x) x).transpose*B (f x) x) i j=((B (f x) x).transpose*B (f x) x) j i
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have Gpos (x : X) (z : Tangent) (nz : z≠0) : 0<spinPhysicalQuadratic (G x) z := by
    change 0<spinPhysicalQuadratic ((B (f x) x).transpose*B (f x) x) z
    rw [physical_quadratic_of_squared_real_frame]
    have nv : (B (f x) x).mulVec z≠0 := fun eq=>nz (Bzero (f x) x (A.memSource (f x)) z eq)
    obtain ⟨i,hi⟩ : ∃ i,(B (f x) x).mulVec z i≠0 := by
      by_contra no
      apply nv
      funext i
      exact not_ne_iff.mp (fun eq=>no ⟨i,eq⟩)
    exact Finset.sum_pos' (fun j _=>sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  let N (p : M) (x : X) := B p x*actualSpinFrame (G x)
  have Fc := continuous_cholesky_dual_of_the_same_positive_three_gram G Gc Gsym Gpos
  have Nc (p : M) : ContinuousOn (N p) (f ⁻¹' (A.chart p).source) :=
    (Bc p).mul Fc.continuousOn
  have Ns (p q : M) (x : X) (hp : good p x) (hq : good q x) :
      N q x=R q p x*N p x := by
    change B q x*actualSpinFrame (G x)=R q p x*(B p x*actualSpinFrame (G x))
    rw [Bsame p q x hp hq,Matrix.mul_assoc]
  have Ng (p : M) (x : X) (hp : good p x) : (N p x).transpose*N p x=1 := by
    change (B p x*actualSpinFrame (G x)).transpose*(B p x*actualSpinFrame (G x))=1
    rw [Matrix.transpose_mul,←Matrix.mul_assoc,Matrix.mul_assoc (actualSpinFrame (G x)).transpose,←Gread p x hp]
    exact (actual_spin_dual_frame_reads_metric (G x) (Gsym x) (Gpos x)).2
  let hand (x : X) := (N (f x) x).det
  have hnRead (p : M) (x : X) (hp : good p x) : hand x=(N p x).det := by
    change (N (f x) x).det=_
    rw [Ns p (f x) x hp (A.memSource (f x)),Matrix.det_mul,(ortho x (f x) p (A.memSource (f x)) hp).2.1,one_mul]
  have handUnit (x : X) : hand x*hand x=1 := by
    have eq := congrArg Matrix.det (Ng (f x) x (A.memSource (f x)))
    simpa only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one,hand] using eq
  have handC : Continuous hand := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let p := f x
    have Uo : IsOpen (f ⁻¹' (A.chart p).source) := (A.chart p).open_source.preimage f.continuous
    have hx : x∈f ⁻¹' (A.chart p).source := A.memSource (f x)
    have bc := (Nc p x hx).continuousAt (Uo.mem_nhds hx)
    have ent (i j : Fin 3) : Continuous (fun F : SpinRealMatrix=>F i j) :=
      (continuous_apply j).comp (continuous_apply i)
    have detC : Continuous (fun F : SpinRealMatrix=>F.det) := by
      simp only [Matrix.det_fin_three]
      fun_prop
    exact (detC.continuousAt.comp bc).congr_of_eventuallyEq
      ((Uo.eventually_mem hx).mono (fun y hy=>hnRead p y hy))
  let T (x : X) := actualSpinFrameOrientation (hand x)
  have Tc : Continuous T := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases e : i=j
    · subst j
      by_cases z : i=0
      · simpa only [T,actualSpinFrameOrientation,Matrix.diagonal_apply_eq,z,ite_true] using handC
      · simpa only [T,actualSpinFrameOrientation,Matrix.diagonal_apply_eq,z,ite_false] using
          (continuous_const : Continuous (fun _ : X=>(1:ℝ)))
    · simpa only [T,actualSpinFrameOrientation,Matrix.diagonal_apply_ne _ e] using
        (continuous_const : Continuous (fun _ : X=>(0:ℝ)))
  refine ⟨{
    mat := fun p x=>N p x*T x
    continuous := fun p=>(Nc p).mul Tc.continuousOn
    orthogonal := ?_
    positive_det := ?_
    same_frame := ?_ }⟩
  · intro p x hp
    have tie := actual_spin_orientation_diagonal_exact (hand x) (handUnit x)
    change (N p x*T x).transpose*(N p x*T x)=1
    rw [Matrix.transpose_mul,←Matrix.mul_assoc,Matrix.mul_assoc (T x).transpose,
      Ng p x hp,Matrix.mul_one,tie.1,tie.2.1]
  · intro p x hp
    change (N p x*T x).det=1
    rw [Matrix.det_mul,(actual_spin_orientation_diagonal_exact (hand x) (handUnit x)).2.2,
      ←hnRead p x hp,handUnit]
  · intro p q x hp hq
    change N q x*T x=R q p x*(N p x*T x)
    rw [Ns p q x hp hq,Matrix.mul_assoc]

#print axioms one_original_physical_atlas_owns_a_single_continuous_oriented_orthonormal_frame_over_each_compact_contraction
end
end EMClassification.Tod3.SpinClifford
