import integration_tod3.SpinActualBranchCoverLifting
import integration_tod3.SpinActualSphericalProductSignCover

/-! Coherent comparisons to a single physical orthonormal frame on one
spherical band. The quaternion branch at each point is only a local
branch. Its common signs come from the actual double cover of the whole
band, with the original spin transition inserted before comparing
branches. No assumptions on the topology of the written chart
intersections, or on connectedness of the doubled manifold, are used. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function PairedGeometry SpinObstruction
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

theorem actual_spin_quaternion_product_of_two_continuous_fields_at
    {X : Type*} [TopologicalSpace X] (a b : X→NativeSpinQuaternion) (x : X)
    (ac : ContinuousAt a x) (bc : ContinuousAt b x) :
    ContinuousAt (fun y=>nativeSpinQProduct (a y) (b y)) x := by
  have u : ContinuousAt (fun y=>(a y).1) x := continuous_fst.continuousAt.comp ac
  have v : ContinuousAt (fun y=>(b y).1) x := continuous_fst.continuousAt.comp bc
  have A (j : Ix3) : ContinuousAt (fun y=>(a y).2 j) x :=
    ((continuous_apply j).comp continuous_snd).continuousAt.comp ac
  have B (j : Ix3) : ContinuousAt (fun y=>(b y).2 j) x :=
    ((continuous_apply j).comp continuous_snd).continuousAt.comp bc
  have sc : ContinuousAt (fun y=>(nativeSpinQProduct (a y) (b y)).1) x := by
    change ContinuousAt (fun y=>(a y).1*(b y).1-
      ((a y).2 0*(b y).2 0+(a y).2 1*(b y).2 1+(a y).2 2*(b y).2 2)) x
    exact (u.mul v).sub ((((A 0).mul (B 0)).add ((A 1).mul (B 1))).add ((A 2).mul (B 2)))
  have cr (j : Ix3) : ContinuousAt (fun y=>cross3 (a y).2 (b y).2 j) x := by
    fin_cases j
    · exact ((A 1).mul (B 2)).sub ((A 2).mul (B 1))
    · exact ((A 2).mul (B 0)).sub ((A 0).mul (B 2))
    · exact ((A 0).mul (B 1)).sub ((A 1).mul (B 0))
  have vc (j : Ix3) : ContinuousAt (fun y=>(nativeSpinQProduct (a y) (b y)).2 j) x := by
    change ContinuousAt (fun y=>(a y).1*(b y).2 j+(b y).1*(a y).2 j-
      cross3 (a y).2 (b y).2 j) x
    exact ((u.mul (B j)).add (v.mul (A j))).sub (cr j)
  exact sc.prodMk (continuousAt_pi.mpr vc)

theorem actual_spin_quaternion_product_of_two_smooth_fields_at
    (a b : SpaceModel→NativeSpinQuaternion) (x : SpaceModel)
    (a₀ : ContDiffAt ℝ ∞ (fun y=>(a y).1) x)
    (a₁ : ∀ i,ContDiffAt ℝ ∞ (fun y=>(a y).2 i) x)
    (b₀ : ContDiffAt ℝ ∞ (fun y=>(b y).1) x)
    (b₁ : ∀ i,ContDiffAt ℝ ∞ (fun y=>(b y).2 i) x) :
    ContDiffAt ℝ ∞ (fun y=>(nativeSpinQProduct (a y) (b y)).1) x ∧
    ∀ i,ContDiffAt ℝ ∞ (fun y=>(nativeSpinQProduct (a y) (b y)).2 i) x := by
  constructor
  · change ContDiffAt ℝ ∞ (fun y=>(a y).1*(b y).1-
      ((a y).2 0*(b y).2 0+(a y).2 1*(b y).2 1+(a y).2 2*(b y).2 2)) x
    exact (a₀.mul b₀).sub ((((a₁ 0).mul (b₁ 0)).add ((a₁ 1).mul (b₁ 1))).add ((a₁ 2).mul (b₁ 2)))
  · intro i
    have cr (j : Ix3) : ContDiffAt ℝ ∞ (fun y=>cross3 (a y).2 (b y).2 j) x := by
      fin_cases j
      · exact ((a₁ 1).mul (b₁ 2)).sub ((a₁ 2).mul (b₁ 1))
      · exact ((a₁ 2).mul (b₁ 0)).sub ((a₁ 0).mul (b₁ 2))
      · exact ((a₁ 0).mul (b₁ 1)).sub ((a₁ 1).mul (b₁ 0))
    change ContDiffAt ℝ ∞ (fun y=>(a y).1*(b y).2 i+(b y).1*(a y).2 i-
      cross3 (a y).2 (b y).2 i) x
    exact ((a₀.mul (b₁ i)).add (b₀.mul (a₁ i))).sub (cr i)

private theorem actual_spin_compare_sign_product_right
    (z : ZMod 2) (u v : NativeSpinQuaternion) :
    nativeSpinQProduct u (actualSpinLiftSign z v)=actualSpinLiftSign z (nativeSpinQProduct u v) := by
  by_cases hz : z=0
  · simp only [actualSpinLiftSign,ite_eq_left hz]
  · simp only [actualSpinLiftSign,ite_eq_right hz,actual_spin_quaternion_product_neg_right]

private theorem actual_spin_compare_identity_product (u : NativeSpinQuaternion) :
    nativeSpinQProduct actualSpinQOne u=u := by
  apply Prod.ext
  · simp [nativeSpinQProduct,actualSpinQOne,dot]
  · funext i
    fin_cases i <;> simp [nativeSpinQProduct,actualSpinQOne,cross3,Matrix.vecHead,Matrix.vecTail]

universe u v

theorem actual_spin_one_true_spherical_collar_compares_all_its_old_spin_frames_to_the_same_reference_without_any_connected_pair_hypothesis
    {X : Type u} [TopologicalSpace X] {I : Type v} {J : Set ℝ}
    (Jc : Convex ℝ J) (physical : X≃ₜ J×ActualEndUnitSphere) (base : X)
    (V : I→Set X) (vo : ∀ i,IsOpen (V i))
    (L : I→I→X→NativeSpinQuaternion) (R : I→X→SpinRealMatrix)
    (Lu : ∀ i j x,x∈V i→x∈V j→nativeSpinQNorm (L i j x)=1)
    (Li : ∀ i x,x∈V i→L i i x=actualSpinQOne)
    (Lc : ∀ i j k x,x∈V i→x∈V j→x∈V k→
      nativeSpinQProduct (L j k x) (L i j x)=L i k x)
    (Ls : ∀ i j x,x∈V i→x∈V j→ContinuousAt (L i j) x)
    (rotation : ∀ i j x,x∈V i→x∈V j→nativeSpinQMatrix (L i j x)*R i x=R j x)
    (pick : X→I) (W : X→Set X) (wo : ∀ a,IsOpen (W a)) (own : ∀ a,a∈W a)
    (inc : ∀ a,W a⊆V (pick a)) (l : X→X→NativeSpinQuaternion)
    (ls : ∀ a x,x∈W a→ContinuousAt (l a) x)
    (lr : ∀ a x,x∈W a→nativeSpinQNorm (l a x)=1 ∧ nativeSpinQMatrix (l a x)=R (pick a) x) :
    ∃ Q : I→X→NativeSpinQuaternion,
      (∀ i x,x∈V i→nativeSpinQNorm (Q i x)=1 ∧ nativeSpinQMatrix (Q i x)=R i x) ∧
      (∀ i j x,x∈V i→x∈V j→nativeSpinQProduct (L i j x) (Q i x)=Q j x) ∧
      ∀ i a x,x∈W a→x∈V i→∃ z : ZMod 2,
        Q i=ᶠ[𝓝 x] fun y=>actualSpinLiftSign z (nativeSpinQProduct (L (pick a) i y) (l a y)) := by
  let B (a b : X) (y : X) := nativeSpinQProduct (L (pick a) (pick b) y) (l a y)
  let d (a b : X) (y : X) := actualNativeRelativeSpinSign (B a b y) (l b y)
  have row (a b x : X) (ha : x∈W a) (hb : x∈W b) :
      nativeSpinQNorm (B a b x)=1 ∧ nativeSpinQMatrix (B a b x)=nativeSpinQMatrix (l b x) := by
    unfold B
    rw [actual_spin_quaternion_norm_product,Lu _ _ x (inc a ha) (inc b hb),(lr a x ha).1,one_mul,
      actual_spin_quaternion_real_rotation_composes,(lr a x ha).2,
      rotation _ _ x (inc a ha) (inc b hb),(lr b x hb).2]
    exact ⟨rfl,rfl⟩
  have reads (a b x : X) (ha : x∈W a) (hb : x∈W b) :
      actualSpinLiftSign (d a b x) (l b x)=B a b x :=
    (actual_native_relative_spin_sign_reads _ _ (row a b x ha hb).1 (lr b x hb).1 (row a b x ha hb).2).2
  let C : ActualSignCocycleCover X := {
    U := W
    open_U := wo
    mem_U := own
    sign := d
    localSign := by
      intro a b x h
      have g := actual_spin_quaternion_product_of_two_continuous_fields_at
        (L (pick a) (pick b)) (l a) x (Ls _ _ x (inc a h.1) (inc b h.2)) (ls a x h.1)
      apply actual_native_relative_spin_sign_locally_constant (B a b) (l b) x
        (actual_quaternion_pair_continuous_at _ _ x g (ls b x h.2))
      filter_upwards [((wo a).inter (wo b)).eventually_mem h] with y hy
      exact ⟨(row a b y hy.1 hy.2).1,(lr b y hy.2).1,(row a b y hy.1 hy.2).2⟩
    self := by
      intro a x h
      have g := reads a a x h h
      have w : B a a x=l a x := by
        unfold B
        rw [Li (pick a) x (inc a h),actual_spin_compare_identity_product]
      apply actual_spin_lift_sign_injective _ (lr a x h).1
      simpa only [w,show actualSpinLiftSign (0:ZMod 2) (l a x)=l a x from ite_eq_left rfl] using g
    cycle := by
      intro a b c x ha hb hc
      apply actual_spin_lift_sign_injective _ (lr c x hc).1
      have g : nativeSpinQProduct (L (pick b) (pick c) x) (B a b x)=B a c x := by
        unfold B
        rw [←actual_spin_quaternion_product_assoc,Lc _ _ _ x (inc a ha) (inc b hb) (inc c hc)]
      calc
        _=actualSpinLiftSign (d a b x) (actualSpinLiftSign (d b c x) (l c x)) :=
          (actual_spin_lift_sign_add _ _ _).symm
        _=actualSpinLiftSign (d a b x) (B b c x) := by rw [reads b c x hb hc]
        _=nativeSpinQProduct (L (pick b) (pick c) x) (actualSpinLiftSign (d a b x) (l b x)) :=
          (actual_spin_compare_sign_product_right _ _ _).symm
        _=B a c x := by rw [reads a b x ha hb,g]
        _=_ := (reads a c x ha hc).symm }
  obtain ⟨s,sl,sg⟩ := actual_spherical_product_collar_signs_gauge_off Jc physical C base
  let p (a x : X) := actualSpinLiftSign (s a x) (l a x)
  have hq (a b x : X) (ha : x∈W a) (hb : x∈W b) :
      nativeSpinQProduct (L (pick a) (pick b) x) (p a x)=p b x := by
    have g := sg a b x ⟨ha,hb⟩
    change s b x-s a x=d a b x at g
    have e : s a x+d a b x=s b x := by rw [←g]; abel
    unfold p
    rw [actual_spin_compare_sign_product_right]
    change actualSpinLiftSign (s a x) (B a b x)=actualSpinLiftSign (s b x) (l b x)
    rw [←reads a b x ha hb,actual_spin_lift_sign_add,e]
  let Q (i : I) (x : X) := nativeSpinQProduct (L (pick x) i x) (p x x)
  have use (i : I) (a x : X) (ha : x∈W a) (hi : x∈V i) :
      Q i x=nativeSpinQProduct (L (pick a) i x) (p a x) := by
    unfold Q
    rw [←hq a x x ha (own x),←actual_spin_quaternion_product_assoc,
      Lc _ _ _ x (inc a ha) (inc x (own x)) hi]
  refine ⟨Q,?_,?_,?_⟩
  · intro i x hx
    have h := actual_spin_lift_sign_preserves_physical_matrix (s x x) (l x x)
    change nativeSpinQNorm (p x x)=nativeSpinQNorm (l x x) ∧
      nativeSpinQMatrix (p x x)=nativeSpinQMatrix (l x x) at h
    unfold Q
    rw [actual_spin_quaternion_norm_product,Lu _ _ x (inc x (own x)) hx,h.1,(lr x x (own x)).1,one_mul,
      actual_spin_quaternion_real_rotation_composes,h.2,(lr x x (own x)).2,
      rotation _ _ x (inc x (own x)) hx]
    exact ⟨rfl,rfl⟩
  · intro i j x hi hj
    unfold Q
    rw [←actual_spin_quaternion_product_assoc,Lc _ _ _ x (inc x (own x)) hi hj]
  · intro i a x ha hi
    refine ⟨s a x,?_⟩
    filter_upwards [(wo a).eventually_mem ha,(vo i).eventually_mem hi,sl a x ha] with y hW hV S
    change s a y=s a x at S
    rw [use i a y hW hV]
    unfold p
    rw [S,actual_spin_compare_sign_product_right]

#print axioms actual_spin_quaternion_product_of_two_continuous_fields_at
#print axioms actual_spin_quaternion_product_of_two_smooth_fields_at
#print axioms actual_spin_one_true_spherical_collar_compares_all_its_old_spin_frames_to_the_same_reference_without_any_connected_pair_hypothesis
end
end EMClassification.Tod3.SpinClifford
