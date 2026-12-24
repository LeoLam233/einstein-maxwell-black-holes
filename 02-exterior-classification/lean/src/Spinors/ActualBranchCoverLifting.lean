import integration_tod3.SpinActualPhysicalPreliftCorrection
import integration_tod3.SpinActualSphericalSignCover

/-! On a true simply connected overlap the local smooth quaternion
branches of one physical rotation can be chosen coherently. The proof
builds no artificial spinors: the discrete cover is the sign quotient
of these very branches, and the resulting lift has each correct local
germ up to one constant central sign. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry SpinObstruction
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000

structure ActualLocalQuaternionRotationLiftCover (X : Type*) [TopologicalSpace X]
    (R : X→SpinRealMatrix) where
  U : X→Set X
  openU : ∀ i,IsOpen (U i)
  own : ∀ i,i∈U i
  L : X→X→NativeSpinQuaternion
  continuous : ∀ i,ContinuousOn (L i) (U i)
  reads : ∀ i x,x∈U i→nativeSpinQNorm (L i x)=1 ∧ nativeSpinQMatrix (L i x)=R x

theorem actual_quaternion_pair_continuous_at
    {X : Type*} [TopologicalSpace X] (f g : X→NativeSpinQuaternion)
    (x : X) (F : ContinuousAt f x) (G : ContinuousAt g x) :
    ContinuousAt (fun y=>actualNativeQuaternionPair (f y) (g y)) x := by
  have a : ContinuousAt (fun y=>(f y).1) x := continuous_fst.continuousAt.comp F
  have b : ContinuousAt (fun y=>(g y).1) x := continuous_fst.continuousAt.comp G
  have c (j : Ix3) : ContinuousAt (fun y=>(f y).2 j) x :=
    ((continuous_apply j).comp continuous_snd).continuousAt.comp F
  have d (j : Ix3) : ContinuousAt (fun y=>(g y).2 j) x :=
    ((continuous_apply j).comp continuous_snd).continuousAt.comp G
  unfold actualNativeQuaternionPair dot
  exact (a.mul b).add ((((c 0).mul (d 0)).add ((c 1).mul (d 1))).add ((c 2).mul (d 2)))

def ActualLocalQuaternionRotationLiftCover.signCover
    {X : Type*} [TopologicalSpace X] {R : X→SpinRealMatrix}
    (A : ActualLocalQuaternionRotationLiftCover X R) : ActualSignCocycleCover X := by
  let sign := fun i j x=>actualNativeRelativeSpinSign (A.L i x) (A.L j x)
  have signRead (i j x : X) (hi : x∈A.U i) (hj : x∈A.U j) :
      actualSpinLiftSign (sign i j x) (A.L j x)=A.L i x :=
    (actual_native_relative_spin_sign_reads _ _ (A.reads _ _ hi).1 (A.reads _ _ hj).1
      ((A.reads _ _ hi).2.trans (A.reads _ _ hj).2.symm)).2
  refine { U := A.U
           open_U := A.openU
           mem_U := A.own
           sign := sign
           localSign := ?_
           self := ?_
           cycle := ?_ }
  · intro i j x h
    have F := (A.continuous i x h.1).continuousAt ((A.openU i).mem_nhds h.1)
    have G := (A.continuous j x h.2).continuousAt ((A.openU j).mem_nhds h.2)
    apply actual_native_relative_spin_sign_locally_constant (A.L i) (A.L j) x
      (actual_quaternion_pair_continuous_at _ _ x F G)
    filter_upwards [((A.openU i).inter (A.openU j)).eventually_mem h] with y hy
    exact ⟨(A.reads i y hy.1).1,(A.reads j y hy.2).1,
      (A.reads i y hy.1).2.trans (A.reads j y hy.2).2.symm⟩
  · intro i x h
    apply actual_spin_lift_sign_injective _ (A.reads i x h).1
    exact (signRead i i x h h).trans (ite_eq_left rfl).symm
  · intro i j k x hi hj hk
    apply actual_spin_lift_sign_injective _ (A.reads k x hk).1
    calc
      actualSpinLiftSign (sign i j x+sign j k x) (A.L k x)=
          actualSpinLiftSign (sign i j x) (actualSpinLiftSign (sign j k x) (A.L k x)) :=
        (actual_spin_lift_sign_add _ _ _).symm
      _=actualSpinLiftSign (sign i j x) (A.L j x) := by rw [signRead _ _ _ hj hk]
      _=A.L i x := signRead _ _ _ hi hj
      _=actualSpinLiftSign (sign i k x) (A.L k x) := (signRead _ _ _ hi hk).symm

theorem ActualLocalQuaternionRotationLiftCover.one_lift_on_same_simply_connected_overlap
    {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    {R : X→SpinRealMatrix} (A : ActualLocalQuaternionRotationLiftCover X R) (b : X) :
    ∃ L : X→NativeSpinQuaternion,(∀ x,nativeSpinQNorm (L x)=1 ∧ nativeSpinQMatrix (L x)=R x) ∧
      ∀ i x,x∈A.U i→∃ z : ZMod 2,L=ᶠ[𝓝 x](fun y=>actualSpinLiftSign z (A.L i y)) := by
  obtain ⟨c,lc,cc⟩ := actual_spherical_seam_signs_gauge_off A.signCover b
  let L := fun x=>actualSpinLiftSign (c x x) (A.L x x)
  have correct (i j x : X) (hi : x∈A.U i) (hj : x∈A.U j) :
      actualSpinLiftSign (c i x) (A.L i x)=actualSpinLiftSign (c j x) (A.L j x) := by
    let d := actualNativeRelativeSpinSign (A.L i x) (A.L j x)
    have H := (actual_native_relative_spin_sign_reads _ _ (A.reads i x hi).1 (A.reads j x hj).1
      ((A.reads i x hi).2.trans (A.reads j x hj).2.symm)).2
    have E : c j x-c i x=d := cc i j x ⟨hi,hj⟩
    have P : c i x+d=c j x := by
      rw [←E]
      abel
    change actualSpinLiftSign d (A.L j x)=A.L i x at H
    rw [←H,actual_spin_lift_sign_add,P]
  refine ⟨L,fun x=>?_,?_⟩
  · obtain ⟨e,f⟩ := actual_spin_lift_sign_preserves_physical_matrix (c x x) (A.L x x)
    exact ⟨e.trans (A.reads x x (A.own x)).1,f.trans (A.reads x x (A.own x)).2⟩
  · intro i x hx
    refine ⟨c i x,?_⟩
    filter_upwards [lc i x hx,(A.openU i).eventually_mem hx] with y hy h
    change c i y=c i x at hy
    change actualSpinLiftSign (c y y) (A.L y y)=actualSpinLiftSign (c i x) (A.L i y)
    rw [correct y i y (A.own y) h,hy]

#print axioms ActualLocalQuaternionRotationLiftCover.signCover
#print axioms ActualLocalQuaternionRotationLiftCover.one_lift_on_same_simply_connected_overlap
end
end EMClassification.Tod3.SpinClifford
