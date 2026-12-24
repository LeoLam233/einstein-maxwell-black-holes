import C30RSeatSpin.OriginalPhysicalTheSameModTwoAngularFillingsRemoveTheTrueCollarSpinSignMonodromyR2
import integration_tod3.SpinActualOneSphericalCollarGluingUsesItsPhysicalSignCoverRatherThanConnectedChartIntersections

/-! The angular fillings are used on their own material band. The actual
contracting radial product transports the mod-two chains; the same physical
quaternion transition maps then agree after changing only local central
signs. Neither of the actual frames nor the physical reflection is changed.
The existence of a stable reference frame remains a separate degree-two
question. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5600000

private theorem markedNativeChainPush_comp
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (r : C(X,Y)) (i : C(Y,Z)) (n : ℕ) (z : NativeChain X n) :
    nativeChainPush i n (nativeChainPush r n z)=nativeChainPush (i.comp r) n z := by
  have e : (nativeChainPush i n).comp (nativeChainPush r n)=nativeChainPush (i.comp r) n := by
    apply Finsupp.lhom_ext
    intro p a
    have h : Finsupp.single p a=a • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [h,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,nativeChainPush_on_generator,ContinuousMap.comp_assoc]
  exact LinearMap.congr_fun e z

private theorem markedNativeChainPush_id
    {X : Type*} [TopologicalSpace X] (n : ℕ) (z : NativeChain X n) :
    nativeChainPush (ContinuousMap.id X) n z=z := by
  have e : (nativeChainPush (ContinuousMap.id X) n)=LinearMap.id := by
    apply Finsupp.lhom_ext
    intro p a
    have h : Finsupp.single p a=a • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [h,map_smul,map_smul]
    congr 1
    simp only [nativeChainPush_on_generator,ContinuousMap.id_comp,LinearMap.id_apply]
  exact LinearMap.congr_fun e z

private theorem markedActualNativeOneBoundaryPush
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (z : NativeChain X 1) (hz : nativeDel1 X z=0) :
    nativeDel1 Y (nativeChainPush f 1 z)=0 := by
  let V : NativeVertices X →ₗ[ZMod 2] NativeVertices Y := Finsupp.lmapDomain (ZMod 2) (ZMod 2) f
  have t : (nativeDel1 Y).comp (nativeChainPush f 1)=V.comp (nativeDel1 X) := by
    apply Finsupp.lhom_ext
    intro p r
    have h : Finsupp.single p r=r • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [h,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,nativeChainPush_on_generator,nativeDel1_on_pointed_simplex,
      ContinuousMap.comp_apply,map_sub]
    simp [V,Finsupp.mapDomain_single]
  change ((nativeDel1 Y).comp (nativeChainPush f 1)) z=0
  rw [t,LinearMap.comp_apply,hz,map_zero]

theorem the_original_mod_two_fillings_of_the_same_actual_angle_pay_the_full_convex_radial_collar
    {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y]
    {J : Set ℝ} (Jc : Convex ℝ J) (physical : B ≃ₜ J×Y) (base : B)
    (filled : ∀ z : NativeChain Y 1,nativeDel1 Y z=0→∃w : NativeChain Y 2,nativeDel2 Y w=z)
    (z : NativeChain B 1) (hz : nativeDel1 B z=0) :
    ∃ w : NativeChain B 2,nativeDel2 B w=z := by
  let j₀ : J := (physical base).1
  let r : C(B,Y) := ⟨fun x=>(physical x).2,continuous_snd.comp physical.continuous⟩
  let i : C(Y,B) := ⟨fun y=>physical.symm (j₀,y),physical.symm.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let w (z : unitInterval×B) : ℝ := (1-(z.1:ℝ))*(physical z.2).1.val+(z.1:ℝ)*j₀.val
  have hw (z : unitInterval×B) : w z∈J :=
    Jc (physical z.2).1.property j₀.property (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel 1 (z.1:ℝ))
  have cw : Continuous w := by
    have t := continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : unitInterval×B→unitInterval))
    have v := continuous_subtype_val.comp (continuous_fst.comp
      (physical.continuous.comp (continuous_snd : Continuous (Prod.snd : unitInterval×B→B))))
    exact ((continuous_const.sub t).mul v).add (t.mul continuous_const)
  let H : (ContinuousMap.id B).Homotopy (i.comp r) := by
    refine ⟨⟨fun z=>physical.symm (⟨w z,hw z⟩,r z.2),
      physical.symm.continuous.comp ((cw.subtype_mk hw).prodMk (r.continuous.comp continuous_snd))⟩,?_,?_⟩
    · intro x
      change physical.symm (⟨w (0,x),hw (0,x)⟩,(physical x).2)=x
      have eq : (⟨w (0,x),hw (0,x)⟩ : J)=(physical x).1 := Subtype.ext (by simp [w])
      rw [eq]
      exact physical.symm_apply_apply x
    · intro x
      change physical.symm (⟨w (1,x),hw (1,x)⟩,(physical x).2)=physical.symm (j₀,(physical x).2)
      have eq : (⟨w (1,x),hw (1,x)⟩ : J)=j₀ := Subtype.ext (by simp [w])
      rw [eq]
  have q : nativeDel1 Y (nativeChainPush r 1 z)=0 := markedActualNativeOneBoundaryPush r z hz
  obtain ⟨a,ha⟩ := filled _ q
  refine ⟨originalActualOneChainPrism H z+nativeChainPush i 2 a,?_⟩
  have mod₂ (c : NativeChain B 1) : c+c=0 := by
    ext x
    exact (show ∀ t : ZMod 2,t+t=0 by decide) _
  rw [map_add,the_genuine_original_degree_one_prism_compares_its_two_actual_endpoint_pushes,
    hz,map_zero,add_zero,markedNativeChainPush_id,nativeDel2_push,ha,markedNativeChainPush_comp,
    add_assoc,mod₂,add_zero]

theorem the_actual_spin_signs_on_one_real_counted_collar_are_gauged_off_by_the_same_original_angular_cycles
    {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y]
    [PathConnectedSpace B] [LocallyPathConnectedSpace B]
    {J : Set ℝ} (Jc : Convex ℝ J) (physical : B ≃ₜ J×Y)
    (A : ActualSignCocycleCover B) (base : B)
    (filled : ∀ z : NativeChain Y 1,nativeDel1 Y z=0→∃w : NativeChain Y 2,nativeDel2 Y w=z) :
    ∃ a : B→B→ZMod 2,
      (∀ i x,x∈A.U i→a i=ᶠ[𝓝 x] fun _=>a i x) ∧
      ∀ i j x,x∈A.U i ∩ A.U j→a j x-a i x=A.sign i j x :=
  the_same_original_sign_cover_has_locally_constant_gauges_from_its_own_mod_two_angular_fillings A base
    (the_original_mod_two_fillings_of_the_same_actual_angle_pay_the_full_convex_radial_collar Jc physical base filled)

#print axioms the_original_mod_two_fillings_of_the_same_actual_angle_pay_the_full_convex_radial_collar
#print axioms the_actual_spin_signs_on_one_real_counted_collar_are_gauged_off_by_the_same_original_angular_cycles
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

namespace EMClassification.Tod3.SpinClifford
open Set Filter Function PairedGeometry SpinObstruction SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5600000
universe u v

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


theorem actual_spin_one_true_counted_collar_compares_its_own_old_and_reference_frames_using_only_its_mod_two_angular_fillings
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {Y : Type*} [TopologicalSpace Y] {I : Type v} {J : Set ℝ}
    (Jc : Convex ℝ J) (physical : X≃ₜ J×Y) (base : X)
    (filled : ∀ z : NativeChain Y 1,nativeDel1 Y z=0→∃v : NativeChain Y 2,nativeDel2 Y v=z)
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
  obtain ⟨s,sl,sg⟩ := the_actual_spin_signs_on_one_real_counted_collar_are_gauged_off_by_the_same_original_angular_cycles Jc physical C base filled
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

#print axioms actual_spin_one_true_counted_collar_compares_its_own_old_and_reference_frames_using_only_its_mod_two_angular_fillings
end
end EMClassification.Tod3.SpinClifford
