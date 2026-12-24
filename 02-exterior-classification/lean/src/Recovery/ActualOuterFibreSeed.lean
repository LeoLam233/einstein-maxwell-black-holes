import integration_tod3.RecoveryFlatFibre
import integration_tod3.RecoveryEndsDeveloping
import integration_tod3.RecoveryActualOuterChordEstimate

/-! The one genuine far fibre required in the end-restricted covering
argument is constructed from the actual quantitative written end.
There is no separate global injectivity assumption for the development. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric
open scoped Topology
noncomputable section

theorem actual_end_affine_error_lipschitz_ball
    (A : SpaceModel≃ₗᵢ[ℝ]SpaceModel) (f : SpaceModel→SpaceModel)
    (R M : ℝ) {a : SpaceModel} (far : R+M<‖a‖)
    (df : ∀ x,R<‖x‖→DifferentiableAt ℝ f x)
    (dlim : ∀ x,R<‖x‖→‖fderiv ℝ f x-A.toContinuousLinearEquiv.toContinuousLinearMap‖≤(1/2:ℝ)) :
    LipschitzOnWith (1/2) (fun x=>f x-A x) (closedBall (A.symm a) M) := by
  let S := closedBall (A.symm a) M
  let L := A.toContinuousLinearEquiv.toContinuousLinearMap
  have sz (x : SpaceModel) (hx : x∈S) : R<‖x‖ := by
    have E : ‖x-A.symm a‖≤M := by simpa only [mem_closedBall,dist_eq_norm] using (show x∈closedBall (A.symm a) M from hx)
    have D : ‖A.symm a‖≤‖x‖+‖x-A.symm a‖ := by
      have P := norm_sub_le x (x-A.symm a)
      rw [sub_sub_cancel] at P
      exact P
    rw [A.symm.norm_map] at D
    linarith only [D,E,far]
  have H (x : SpaceModel) (hx : x∈S) :
      HasFDerivAt (fun y=>f y-A y) (fderiv ℝ f x-L) x :=
    (df x (sz x hx)).hasFDerivAt.sub L.hasFDerivAt
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  change ‖(f x-A x)-(f y-A y)‖≤(1/2:ℝ)*‖x-y‖
  have CV : Convex ℝ S := convex_closedBall _ _
  exact CV.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz=>(H z hz).hasFDerivWithinAt) (fun z hz=>dlim z (sz z hz)) hy hx

theorem actual_developing_has_one_far_physical_fibre
    {M : Type*} (Y : M→SpaceModel) (outer : SpaceModel→M)
    (A : SpaceModel≃ₗᵢ[ℝ]SpaceModel) (R M0 Q : ℝ)
    (_hM : 0≤M0) (far : R+M0≤Q)
    (past : ∀ y,Q<‖Y y‖→∃ x,R<‖x‖ ∧ y=outer x)
    (err : ∀ x,R<‖x‖→‖Y (outer x)-A x‖≤M0)
    (df : ∀ x,R<‖x‖→DifferentiableAt ℝ (Y ∘ outer) x)
    (dlim : ∀ x,R<‖x‖→‖fderiv ℝ (Y ∘ outer) x-A.toContinuousLinearEquiv.toContinuousLinearMap‖≤(1/2:ℝ)) :
    ∃ a : SpaceModel,Q<‖a‖ ∧ oneActualFibre Y a := by
  let r : ℝ := max R (max (Q+M0) 0)+1
  let x := r • endUnitAxis (0:Ix3)
  let a := Y (outer x)
  have rr : R<r := by
    have H := le_max_left R (max (Q+M0) 0)
    linarith only [H,show r=max R (max (Q+M0) 0)+1 from rfl]
  have rQ : Q+M0<r := by
    have H := (le_max_left (Q+M0) 0).trans (le_max_right R (max (Q+M0) 0))
    linarith only [H,show r=max R (max (Q+M0) 0)+1 from rfl]
  have r0 : 0<r := by
    have H := (le_max_right (Q+M0) 0).trans (le_max_right R (max (Q+M0) 0))
    linarith only [H,show r=max R (max (Q+M0) 0)+1 from rfl]
  have xn : ‖x‖=r := by
    change ‖r • endUnitAxis (0:Ix3)‖=r
    rw [norm_smul,Real.norm_of_nonneg r0.le,actual_recovery_end_axis_norm,mul_one]
  have xe : ‖a-A x‖≤M0 := err x (xn.symm ▸ rr)
  have za : Q<‖a‖ := by
    have E := norm_sub_le a (a-A x)
    rw [sub_sub_cancel,A.norm_map,xn] at E
    linarith only [E,xe,rQ]
  have L := actual_end_affine_error_lipschitz_ball A (Y ∘ outer) R M0 (far.trans_lt za) df dlim
  refine ⟨a,za,⟨⟨⟨outer x,rfl⟩⟩,?_⟩⟩
  constructor
  intro y z
  apply Subtype.ext
  have Yy : Y y.val=a := y.prop
  have Yz : Y z.val=a := z.prop
  obtain ⟨u,hu,ey⟩ := past y.val (Yy.symm ▸ za)
  obtain ⟨v,hv,ez⟩ := past z.val (Yz.symm ▸ za)
  have U : (Y ∘ outer) u=a := (congrArg Y ey.symm).trans Yy
  have V : (Y ∘ outer) v=a := (congrArg Y ez.symm).trans Yz
  have e := affine_error_fibre_unique A (Y ∘ outer) L
    (affine_error_fibre_ball A _ U (err u hu)) (affine_error_fibre_ball A _ V (err v hv)) (U.trans V.symm)
  rw [ey,ez,e]

#print axioms actual_end_affine_error_lipschitz_ball
#print axioms actual_developing_has_one_far_physical_fibre
end
end EMClassification.Tod3.Recovery
