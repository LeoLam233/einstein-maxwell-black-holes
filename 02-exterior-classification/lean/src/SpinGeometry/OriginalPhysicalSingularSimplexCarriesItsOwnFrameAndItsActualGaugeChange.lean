import C30RSeatSpin.OriginalPhysicalCompactPullbackHasItsOwnOrientedTrivialization
import C30RSeatSpin.OriginalPhysicalRotationLiftOnTrueSingularSimplices

/-! Exact genuine singular pullbacks of the original physical oriented
three-frame bundle. Probability coordinates are used only on the standard
domain simplex. Its map into the original physical manifold can be
arbitrary continuous and meet arbitrarily many of its actual charts.
Two possible frames differ by one genuine continuous SO(3) rotation on
the original domain, even when no one physical chart sees its full image. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Convexity Tod4 PairedGeometry RestHarmonic
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

private def probOfGenuineSimplex (n : ℕ) : Set (Fin (n+1)→ℝ) :=
  {x | (∀i,0≤x i) ∧ ∑ i,x i=1}

private def genuineProbabilityHomeo (n : ℕ) : NativeSimplex n ≃ₜ probOfGenuineSimplex n := by
  classical
  let g : NativeSimplex n→probOfGenuineSimplex n :=
    fun x=>⟨x.weights,x.weights_nonneg,x.total_of_fintype⟩
  let f : probOfGenuineSimplex n→NativeSimplex n :=
    fun x=>by
      let v : Fin (n+1)→₀ℝ := Finsupp.equivFunOnFinite.symm x.val
      have values (i : Fin (n+1)) : v i=x.val i :=
        congrFun (Finsupp.equivFunOnFinite.apply_symm_apply x.val) i
      exact ⟨v,fun i=>by rw [values]; exact x.property.1 i,by
        rw [Finsupp.sum_fintype _ _ (fun _=>rfl)]
        simpa only [values] using x.property.2⟩
  refine { toFun:=g,invFun:=f,left_inv:=?_,right_inv:=?_,continuous_toFun:=?_,continuous_invFun:=?_ }
  · intro x
    apply StdSimplex.ext
    ext i
    rfl
  · intro x
    apply Subtype.ext
    funext i
    rfl
  · exact (continuous_pi (fun i=>StdSimplex.continuous_weights_apply ℝ i)).subtype_mk _
  · apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).continuous_iff.mpr
    exact continuous_subtype_val

private theorem probOfGenuineSimplex_isCompact (n : ℕ) : IsCompact (probOfGenuineSimplex n) := by
  classical
  let M := (Fin (n+1)→ℝ)
  have A : IsClosed {x : M | ∀ i,0≤x i} := by
    convert isClosed_iInter (fun i : Fin (n+1) =>
      isClosed_le (continuous_const : Continuous (fun _ : M=>(0:ℝ))) (continuous_apply i)) using 1
    ext x
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
  have B : IsClosed {x : M | ∑i,x i=1} :=
    isClosed_eq (continuous_finsetSum _ (fun i _=>continuous_apply i)) continuous_const
  have cl : IsClosed (probOfGenuineSimplex n) := A.inter B
  have sub : probOfGenuineSimplex n ⊆ Icc (0 : M) (fun _=>1) := by
    intro x hx
    change (∀i,0≤x i) ∧ (∀i,x i≤1)
    refine ⟨hx.1,fun i=>?_⟩
    have p : x i≤∑j,x j := Finset.single_le_sum (fun j _=>hx.1 j) (Finset.mem_univ i)
    rwa [hx.2] at p
  exact isCompact_Icc.of_isClosed_subset cl sub

private def genuineProbabilityVertex (n : ℕ) : probOfGenuineSimplex n := by
  classical
  let v : Fin (n+1)→ℝ := fun i=>if i=0 then 1 else 0
  refine ⟨v,fun i=>?_,?_⟩
  · by_cases h : i=0 <;> simp [v,h]
  · simp [v]

private theorem genuineProbabilityContraction (n : ℕ) :
    ∃ c : C(unitInterval×probOfGenuineSimplex n,probOfGenuineSimplex n),
      (∀x,c (0,x)=genuineProbabilityVertex n) ∧ ∀x,c (1,x)=x := by
  let P := probOfGenuineSimplex n
  let z := genuineProbabilityVertex n
  let d (p : unitInterval×P) (i : Fin (n+1)) :=
    (1-(p.1:ℝ))*z.val i+(p.1:ℝ)*p.2.val i
  have mem (p : unitInterval×P) : d p∈P := by
    refine ⟨fun i=>add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.property.2) (z.property.1 i))
      (mul_nonneg p.1.property.1 (p.2.property.1 i)),?_⟩
    simp only [d,Finset.sum_add_distrib,←Finset.mul_sum,z.property.2,p.2.property.2,mul_one]
    ring
  have tc : Continuous (fun p : unitInterval×P=>(p.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have xc (i : Fin (n+1)) : Continuous (fun p : unitInterval×P=>p.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have dc : Continuous d := continuous_pi (fun i=>
    ((continuous_const.sub tc).mul continuous_const).add (tc.mul (xc i)))
  let c : C(unitInterval×P,P) := ⟨fun p=>⟨d p,mem p⟩,dc.subtype_mk _⟩
  refine ⟨c,fun x=>?_,fun x=>?_⟩
  · apply Subtype.ext
    funext i
    change (1-((0 : unitInterval):ℝ))*z.val i+((0 : unitInterval):ℝ)*x.val i=z.val i
    simp
  · apply Subtype.ext
    funext i
    change (1-((1 : unitInterval):ℝ))*z.val i+((1 : unitInterval):ℝ)*x.val i=x.val i
    simp

variable {M : Type*} [TopologicalSpace M]
variable (A : ActualSpatialMetricAtlas M) (o : RestActualSpatialClosedOrientedTwo A)
variable {n : ℕ}

structure ActualNativeSingularSimplexPhysicalFrame (f : C(NativeSimplex n,M)) where
  mat : M→NativeSimplex n→SpinRealMatrix
  continuous : ∀p,ContinuousOn (mat p) (f ⁻¹' (A.chart p).source)
  orthogonal : ∀p x,f x∈(A.chart p).source→(mat p x).transpose*mat p x=1
  positive_det : ∀p x,f x∈(A.chart p).source→(mat p x).det=1
  same_frame : ∀p q x,f x∈(A.chart p).source→f x∈(A.chart q).source→
    mat q x=A.signedSpinRotation o p q (A.chart p (f x))*mat p x

theorem one_genuine_singular_simplex_has_a_physical_oriented_frame_of_the_original_atlas_on_its_entire_image
    (f : C(NativeSimplex n,M))
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q)
      ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source)) :
    Nonempty (ActualNativeSingularSimplexPhysicalFrame A o f) := by
  let e := genuineProbabilityHomeo n
  let f' : C(probOfGenuineSimplex n,M) := f.comp ⟨e.symm,e.symm.continuous⟩
  letI : CompactSpace (probOfGenuineSimplex n) := isCompact_iff_compactSpace.mp (probOfGenuineSimplex_isCompact n)
  obtain ⟨c,zero,one⟩ := genuineProbabilityContraction n
  obtain ⟨F⟩ := one_original_physical_atlas_owns_a_single_continuous_oriented_orthonormal_frame_over_each_compact_contraction
    A o f' (genuineProbabilityVertex n) c zero one unit sym pos diff
  have read (x : NativeSimplex n) : f' (e x)=f x := by
    change f (e.symm (e x))=f x
    rw [e.symm_apply_apply]
  have valid (p : M) (x : NativeSimplex n) (h : f x∈(A.chart p).source) :
      f' (e x)∈(A.chart p).source := by rwa [read]
  refine ⟨{
    mat := fun p x=>F.mat p (e x)
    continuous := ?_
    orthogonal := ?_
    positive_det := ?_
    same_frame := ?_ }⟩
  · intro p
    exact (F.continuous p).comp e.continuous.continuousOn (fun x hx=>valid p x hx)
  · intro p x h
    exact F.orthogonal p (e x) (valid p x h)
  · intro p x h
    exact F.positive_det p (e x) (valid p x h)
  · intro p q x hp hq
    simpa only [read] using F.same_frame p q (e x) (valid p x hp) (valid q x hq)

theorem every_two_original_physical_frames_of_one_genuine_singular_simplex_have_one_continuous_native_comparison_rotation
    {f : C(NativeSimplex n,M)}
    (F G : ActualNativeSingularSimplexPhysicalFrame A o f)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v) :
    ∃! R : C(NativeSimplex n,SpinRealMatrix),
      (∀x,(R x).transpose*R x=1 ∧ (R x).det=1) ∧
      (∀p x,f x∈(A.chart p).source→R x=(F.mat p x).transpose*G.mat p x) := by
  let R (x : NativeSimplex n) := (F.mat (f x) x).transpose*G.mat (f x) x
  have read (p : M) (x : NativeSimplex n) (hp : f x∈(A.chart p).source) :
      R x=(F.mat p x).transpose*G.mat p x := by
    let q := f x
    have hq : f x∈(A.chart q).source := A.memSource q
    let W := A.signedSpinRotation o p q (A.chart p (f x))
    have u : W.transpose*W=1 :=
      (A.signed_spin_rotation_is_actual_unit_and_reverse_on_the_same_physical_overlap o unit sym pos hp hq).1
    change (F.mat q x).transpose*G.mat q x=_
    rw [F.same_frame p q x hp hq,G.same_frame p q x hp hq]
    change (W*F.mat p x).transpose*(W*G.mat p x)=_
    rw [Matrix.transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc W.transpose W, u, Matrix.one_mul]
  have rc : Continuous R := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let p := f x
    have Uo : IsOpen (f ⁻¹' (A.chart p).source) := (A.chart p).open_source.preimage f.continuous
    have hx : x∈f ⁻¹' (A.chart p).source := A.memSource p
    have fc := (F.continuous p x hx).continuousAt (Uo.mem_nhds hx)
    have gc := (G.continuous p x hx).continuousAt (Uo.mem_nhds hx)
    have trans : Continuous (fun B : SpinRealMatrix=>B.transpose) :=
      continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
    exact ((trans.continuousAt.comp fc).mul gc).congr_of_eventuallyEq
      ((Uo.eventually_mem hx).mono (fun y hy=>read p y hy))
  refine ⟨⟨R,rc⟩,⟨fun x=>?_,read⟩,?_⟩
  · let p := f x
    have h : f x∈(A.chart p).source := A.memSource p
    change (R x).transpose*R x=1 ∧ (R x).det=1
    rw [read p x h]
    refine ⟨?_,by rw [Matrix.det_mul,Matrix.det_transpose,F.positive_det p x h,G.positive_det p x h,mul_one]⟩
    have detU : IsUnit (F.mat p x).det := by rw [F.positive_det p x h]; exact isUnit_one
    have u : (F.mat p x)*(F.mat p x).transpose=1 := by
      rw [←Matrix.inv_eq_left_inv (F.orthogonal p x h),Matrix.mul_nonsing_inv _ detU]
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,
      ←Matrix.mul_assoc (F.mat p x) (F.mat p x).transpose,u,Matrix.one_mul,
      G.orthogonal p x h]
  · intro Q hQ
    apply ContinuousMap.ext
    intro x
    exact (hQ.2 (f x) x (A.memSource (f x))).trans (read (f x) x (A.memSource (f x))).symm

#print axioms one_genuine_singular_simplex_has_a_physical_oriented_frame_of_the_original_atlas_on_its_entire_image
#print axioms every_two_original_physical_frames_of_one_genuine_singular_simplex_have_one_continuous_native_comparison_rotation
end
end EMClassification.Tod3.SpinClifford
