import integration_tod3.RecoveryActualNativeOriginalRankOneTensorsBeforeAnySpinOrModelCoordinates

/-! Read only the forward identities on the true tangent hyperplane
of the static section: induced h, zero shift, squared lapse, tangential
magnetic vanishing, and the actual normal electric derivative. They
determine both four-dimensional original bilinear forms by polarization
with the real Killing time, and invert the actual rank-one transform. -/
namespace EMClassification.Tod3.Recovery
open Set Function Tod4 RestHarmonic SpinClifford StationaryRotation
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {V:Type*} [AddCommGroup V] [Module ℝ V]

def actualRecoveryStaticForwardMap (T:V) (w:V→ₗ[ℝ]ℝ) (D:ℝ) : V→ₗ[ℝ]V where
  toFun:=rankOne T w D
  map_add' u v:=by simp only [rankOne,map_add,add_div,add_smul];abel
  map_smul' c v:=by
    simp only [rankOne,map_smul,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply,mul_div_assoc]

def actualRecoveryTrueBilinearPull (g:V→ₗ[ℝ]V→ₗ[ℝ]ℝ) (a:V→ₗ[ℝ]V) : V→ₗ[ℝ]V→ₗ[ℝ]ℝ where
  toFun v:=(g (a v)).comp a
  map_add' u v:=by ext w;simp
  map_smul' c v:=by ext w;simp

def actualRecoveryForwardStaticSlots (N:ℝ) (h:SpinRealMatrix) (T:V) (dt dN:V→ₗ[ℝ]ℝ) (dX:V→ₗ[ℝ]SpaceModel)
    (G B:V→ₗ[ℝ]V→ₗ[ℝ]ℝ) : Prop :=
  G T T= -N^2 ∧
  (∀v,dt v=0→G T v=0 ∧ G v T=0) ∧
  (∀v w,dt v=0→dt w=0→G v w=endMatrixPair h (dX v) (dX w)) ∧
  B T T=0 ∧ (∀v,dt v=0→B v T=dN v ∧ B T v= -dN v) ∧
  ∀v w,dt v=0→dt w=0→B v w=0

theorem actual_recovery_only_static_horizontal_data_fix_both_full_real_bilinear_tensors
    (N:ℝ) (h:SpinRealMatrix) (T:V) (dt dN:V→ₗ[ℝ]ℝ) (dX:V→ₗ[ℝ]SpaceModel)
    (t0:dt T=1) (n0:dN T=0) (x0:dX T=0) (G B:V→ₗ[ℝ]V→ₗ[ℝ]ℝ)
    (read:actualRecoveryForwardStaticSlots N h T dt dN dX G B) (v w:V) :
    G v w= -N^2*dt v*dt w+endMatrixPair h (dX v) (dX w) ∧
    B v w=dN v*dt w-dN w*dt v := by
  obtain ⟨tt,gh,space,bb,bt,be⟩:=read
  let hor:=fun a:V=>a-dt a • T
  have dc (a:V) : dt (hor a)=0:=by change dt (a-dt a • T)=0;rw [map_sub,map_smul,t0,smul_eq_mul,mul_one,sub_self]
  have dx (a:V) : dX (hor a)=dX a:=by change dX (a-dt a • T)=_;rw [map_sub,map_smul,x0,smul_zero,sub_zero]
  have dn (a:V) : dN (hor a)=dN a:=by change dN (a-dt a • T)=_;rw [map_sub,map_smul,n0,smul_zero,sub_zero]
  have back (a:V) : hor a+dt a • T=a:=sub_add_cancel _ _
  have exp (g:V→ₗ[ℝ]V→ₗ[ℝ]ℝ) : g v w=
      g (hor v) (hor w)+dt w*g (hor v) T+dt v*(g T (hor w)+dt w*g T T) := by
    calc
      _=g (hor v+dt v • T) (hor w+dt w • T) := by rw [back,back]
      _=_ := by simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul];ring
  constructor
  · rw [exp G,space _ _ (dc v) (dc w),(gh _ (dc v)).2,(gh _ (dc w)).1,tt,dx,dx];ring
  · rw [exp B,be _ _ (dc v) (dc w),(bt _ (dc v)).1,(bt _ (dc w)).2,bb,dn,dn];ring

theorem actual_recovery_only_forward_physical_section_slots_invert_genuine_old_metric_and_electric_field
    (N:ℝ) (np:0<N) (h:SpinRealMatrix) (T:V) (dt dN:V→ₗ[ℝ]ℝ) (dX:V→ₗ[ℝ]SpaceModel)
    (t0:dt T=1) (n0:dN T=0) (x0:dX T=0) (g E:V→ₗ[ℝ]V→ₗ[ℝ]ℝ) :
    let D:=mpScale N
    let w:=(1-D) • dt
    let a:=actualRecoveryStaticForwardMap T w D
    let A:=rankOneInv T w
    actualRecoveryForwardStaticSlots N h T dt dN dX (D • actualRecoveryTrueBilinearPull g a) (actualRecoveryTrueBilinearPull E a) →
    ∀v b:V,g v b=D⁻¹*(-N^2*dt (A v)*dt (A b)+endMatrixPair h (dX (A v)) (dX (A b))) ∧
      E v b=dN (A v)*dt (A b)-dN (A b)*dt (A v) := by
  intro D w a A r v b
  have dp:0<D:=by change 0<((1+N)^2)⁻¹;positivity
  have wt:w T=1-D:=by change (1-D)*dt T=1-D;rw [t0,mul_one]
  have back (x:V) : a (A x)=x:=rank_one_right_inv T w dp.ne' wt x
  obtain ⟨g0,b0⟩:=actual_recovery_only_static_horizontal_data_fix_both_full_real_bilinear_tensors N h T dt dN dX t0 n0 x0
    (D • actualRecoveryTrueBilinearPull g a) (actualRecoveryTrueBilinearPull E a) r (A v) (A b)
  change D*g (a (A v)) (a (A b))=_ at g0
  change E (a (A v)) (a (A b))=_ at b0
  rw [back,back] at g0 b0
  rw [←g0,←mul_assoc,inv_mul_cancel₀ dp.ne',one_mul]
  exact ⟨rfl,b0⟩

#print axioms actual_recovery_only_static_horizontal_data_fix_both_full_real_bilinear_tensors
#print axioms actual_recovery_only_forward_physical_section_slots_invert_genuine_old_metric_and_electric_field
end
end EMClassification.Tod3.Recovery