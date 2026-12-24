import TOD2_REALIZATION_KN_ACTUAL_NATIVE_BL_SHIFTED_CARTESIAN_BILINEAR_R3
import MODEL_FOUNDATION_R3
import TOD4_LEVI_TABLE_R3

/-! The physical Cartesian orientation is positive in the original
(time, radial, outward sphere) product convention. The angular
derivative is the actual projected derivative, at the poles as well. -/
namespace EMClassification.KNConverse
open Set Function
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2050000

def knActualSpatialCartesianAxis (j:Ix4) : Spatial := fun i=>if i.succ=j then 1 else 0

def knActualCartesianOrientationSlots (q:ℝ) (n:Spatial) (j:Ix4) : KNModelVelocity :=
  knActualShiftedCartesianBLSlots q n (if j=0 then 1 else 0) (knActualSpatialCartesianAxis j)

theorem kn_actual_cross_volume_removes_two_radial_projection_terms
    (n u v:Spatial) (q:ℝ) :
    crossVolume n (fun i=>q*(u i-spatialDot n u*n i))
      (fun i=>q*(v i-spatialDot n v*n i))=q^2*crossVolume n u v := by
  unfold crossVolume
  ring

theorem kn_actual_cartesian_columns_have_true_positive_product_orientation
    (n:Spatial) (q:ℝ) :
    (∑σ:Equiv.Perm Ix4, (((Equiv.Perm.sign σ : ℤ):ℝ)) *
      (knActualCartesianOrientationSlots q n (σ 0)).1.1 *
      (knActualCartesianOrientationSlots q n (σ 1)).1.2 *
      crossVolume n (knActualCartesianOrientationSlots q n (σ 2)).2
        (knActualCartesianOrientationSlots q n (σ 3)).2/2)=q^2*spatialDot n n := by
  let u:=knActualSpatialCartesianAxis
  let F:=fun σ:Equiv.Perm Ix4=>
    (((Equiv.Perm.sign σ : ℤ):ℝ)) * (if σ 0=0 then (1:ℝ) else 0) *
      spatialDot n (u (σ 1)) * (q^2*crossVolume n (u (σ 2)) (u (σ 3)))/2
  have C (σ:Equiv.Perm Ix4) :
      (((Equiv.Perm.sign σ : ℤ):ℝ)) *
      (knActualCartesianOrientationSlots q n (σ 0)).1.1 *
      (knActualCartesianOrientationSlots q n (σ 1)).1.2 *
      crossVolume n (knActualCartesianOrientationSlots q n (σ 2)).2
        (knActualCartesianOrientationSlots q n (σ 3)).2/2=F σ := by
    unfold knActualCartesianOrientationSlots knActualShiftedCartesianBLSlots
    dsimp only [F,u]
    rw [kn_actual_cross_volume_removes_two_radial_projection_terms]
  simp_rw [C]
  have Z (σ:Equiv.Perm Ix4) (N:¬σ 0=0):F σ=0:=by simp [F,N]
  have S : ∑σ:Equiv.Perm Ix4,F σ=
      ∑σ ∈ Finset.univ.filter (fun p:Equiv.Perm Ix4=>p 0=0),F σ:=
    (Finset.sum_filter_of_ne fun σ _ h=>fun N=>h (Z σ N)).symm
  rw [S]
  let p₀:Equiv.Perm Ix4:=1
  let p₁:Equiv.Perm Ix4:=Equiv.swap (1:Ix4) 2
  let p₂:Equiv.Perm Ix4:=Equiv.swap (1:Ix4) 3
  let p₃:Equiv.Perm Ix4:=Equiv.swap (2:Ix4) 3
  let p₄:Equiv.Perm Ix4:=p₁*p₃
  let p₅:Equiv.Perm Ix4:=p₃*p₁
  have P : (Finset.univ.filter (fun p:Equiv.Perm Ix4=>p 0=0))={p₀,p₁,p₂,p₃,p₄,p₅}:=by decide
  rw [P]
  have all (p:Equiv.Perm Ix4) :
      (((Equiv.Perm.sign p : ℤ):ℝ))=leviCivita (p 0) (p 1) (p 2) (p 3):=by
    exact (Tod4.leviCivita_at_perm p).symm
  unfold F u knActualSpatialCartesianAxis
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  rw [all p₀,all p₁,all p₂,all p₃,all p₄,all p₅]
  have h00 : p₀ 0=0:=by decide
  have h01 : p₀ 1=1:=by decide
  have h02 : p₀ 2=2:=by decide
  have h03 : p₀ 3=3:=by decide
  have h10 : p₁ 0=0:=by decide
  have h11 : p₁ 1=2:=by decide
  have h12 : p₁ 2=1:=by decide
  have h13 : p₁ 3=3:=by decide
  have h20 : p₂ 0=0:=by decide
  have h21 : p₂ 1=3:=by decide
  have h22 : p₂ 2=2:=by decide
  have h23 : p₂ 3=1:=by decide
  have h30 : p₃ 0=0:=by decide
  have h31 : p₃ 1=1:=by decide
  have h32 : p₃ 2=3:=by decide
  have h33 : p₃ 3=2:=by decide
  have h40 : p₄ 0=0:=by decide
  have h41 : p₄ 1=2:=by decide
  have h42 : p₄ 2=3:=by decide
  have h43 : p₄ 3=1:=by decide
  have h50 : p₅ 0=0:=by decide
  have h51 : p₅ 1=3:=by decide
  have h52 : p₅ 2=1:=by decide
  have h53 : p₅ 3=2:=by decide
  rw [h00,h01,h02,h03,
    h10,h11,h12,h13,
    h20,h21,h22,h23,
    h30,h31,h32,h33,
    h40,h41,h42,h43,
    h50,h51,h52,h53]
  norm_num [Tod4.LeviTable.eps0123,Tod4.LeviTable.eps0213,Tod4.LeviTable.eps0321,
    Tod4.LeviTable.eps0132,Tod4.LeviTable.eps0231,Tod4.LeviTable.eps0312,spatialDot,
    Fin.sum_univ_three,crossVolume]
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_cross_volume_removes_two_radial_projection_terms
#print axioms EMClassification.KNConverse.kn_actual_cartesian_columns_have_true_positive_product_orientation
