import C30RSeatSpin.AngularCone

/-! An actual finite triangulation of the entire original polar cap ball,
relative to the supplied angular triangulation. This closes the conical end
pieces, not the unrestricted bridge across the central compact manifold. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Tod4
open scoped Topology BigOperators
noncomputable section
variable {J:Type*} [Fintype J] [DecidableEq J] {K:Set (Finset J)}

def solidMap (h:Angle ≃ₜ actualSpinBarycentricUnderlying K) (n:Angle) :
    CapBall → actualSpinBarycentricUnderlying (coneCells K) :=
  fun x=>⟨ballWeights h n x.val,weights_member h n x⟩

theorem solid_injective (h:Angle ≃ₜ actualSpinBarycentricUnderlying K) (n:Angle) :
    Injective (solidMap h n) := by
  intro x y eq
  have vv:=congrArg Subtype.val eq
  have apex:=congrFun vv none
  change 1-‖x.val‖=1-‖y.val‖ at apex
  have rad:‖x.val‖=‖y.val‖:=by linarith
  apply Subtype.ext
  by_cases zero:‖x.val‖=0
  · have L:=norm_eq_zero.mp zero
    have R:=norm_eq_zero.mp (rad.symm.trans zero)
    rw [L,R]
  · have ang:polarDirection n x.val=polarDirection n y.val := by
      apply h.injective
      apply Subtype.ext
      funext i
      have e:=congrFun vv (some i)
      change ‖x.val‖*(h (polarDirection n x.val)).val i=
        ‖y.val‖*(h (polarDirection n y.val)).val i at e
      rw [←rad] at e
      exact mul_left_cancel₀ zero e
    calc
      x.val=‖x.val‖ • (polarDirection n x.val).val := (radial_recovery n x.val).symm
      _=‖y.val‖ • (polarDirection n y.val).val := by rw [rad,ang]
      _=y.val := radial_recovery n y.val

theorem solid_surjective (h:Angle ≃ₜ actualSpinBarycentricUnderlying K) (n:Angle) :
    Surjective (solidMap h n) := by
  classical
  intro v
  obtain ⟨T,⟨s,hs,sub⟩,nn,total,out⟩:=v.property
  let r:=∑i:J,v.val (some i)
  have total':v.val none + r=1 := by simpa only [Fintype.sum_option] using total
  have rn:0≤r:=Finset.sum_nonneg (fun i _=>nn (some i))
  have r1:r≤1:=by linarith only [total',nn none]
  by_cases rr:r=0
  · let o:CapBall:=⟨0,by simp⟩
    refine ⟨o,Subtype.ext ?_⟩
    funext i
    cases i with
    | none =>
      change 1-‖(0:SpaceModel)‖=v.val none
      rw [norm_zero,sub_zero]
      linarith only [rr,total']
    | some j =>
      have p:v.val (some j)≤r:=
        Finset.single_le_sum (f:=fun k:J=>v.val (some k)) (fun k _=>nn _) (Finset.mem_univ j)
      change ‖(0:SpaceModel)‖*_ = v.val (some j)
      rw [norm_zero,zero_mul]
      exact le_antisymm (nn _) (p.trans_eq rr)
  · let z:J→ℝ:=fun j=>v.val (some j)/r
    have zr:z∈actualSpinClosedBarycentricSimplex s:=by
      refine ⟨fun j=>div_nonneg (nn _) rn,?_,?_⟩
      · change (∑j:J,v.val (some j)/r)=1
        rw [←Finset.sum_div];exact div_self rr
      · intro j no
        have absent:some j∉T:=fun hh=>no ((coneFace_some s j).1 (sub hh))
        simp only [z,out _ absent,zero_div]
    let z' : actualSpinBarycentricUnderlying K:=⟨z,s,hs,zr⟩
    let a:=h.symm z'
    have ha:h a=z':=h.apply_symm_apply _
    have nr:‖r • a.val‖=r:=by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg rn,angle_unit,mul_one]
    let x:CapBall:=⟨r • a.val,by simpa only [Metric.mem_closedBall,dist_zero_right,nr] using r1⟩
    refine ⟨x,Subtype.ext ?_⟩
    funext i
    cases i with
    | none =>
      change 1-‖r • a.val‖=v.val none
      rw [nr];linarith only [total']
    | some j =>
      change ‖r • a.val‖*(h (polarDirection n (r • a.val))).val j=v.val (some j)
      rw [nr,direction_of_scaled_angle n a r (lt_of_le_of_ne rn (Ne.symm rr)),ha]
      change r*(v.val (some j)/r)=v.val (some j)
      field_simp

def solidHomeomorph (h:Angle ≃ₜ actualSpinBarycentricUnderlying K) (n:Angle) :
    CapBall ≃ₜ actualSpinBarycentricUnderlying (coneCells K) := by
  letI : CompactSpace CapBall:=isCompact_iff_compactSpace.mp (isCompact_closedBall (0:SpaceModel) 1)
  have cf:Continuous (solidMap h n):=((continuous_ball_weights h n).comp continuous_subtype_val).subtype_mk _
  exact Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective _ ⟨solid_injective h n,solid_surjective h n⟩) cf

theorem solid_apex_and_entire_boundary (h:Angle ≃ₜ actualSpinBarycentricUnderlying K) (n:Angle) :
    (let o:CapBall:=⟨0,by simp⟩
     (solidHomeomorph h n o).val none=1 ∧ ∀j:J,(solidHomeomorph h n o).val (some j)=0) ∧
    ∀a:Angle, let x:CapBall:=⟨a.val,by simp [Metric.mem_closedBall,dist_zero_right,angle_unit]⟩
      (solidHomeomorph h n x).val none=0 ∧
      ∀j:J,(solidHomeomorph h n x).val (some j)=(h a).val j := by
  constructor
  · dsimp only
    change 1-‖(0:SpaceModel)‖=1 ∧ ∀j:J, ‖(0:SpaceModel)‖*(h (polarDirection n 0)).val j=0
    simp
  · intro a
    dsimp only
    change 1-‖a.val‖=0 ∧ ∀j:J,‖a.val‖*(h (polarDirection n a.val)).val j=(h a).val j
    have angle : polarDirection n a.val=a := by
      simpa only [one_smul] using direction_of_scaled_angle n a 1 zero_lt_one
    simp [angle_unit,angle]

#print axioms solidHomeomorph
#print axioms solid_apex_and_entire_boundary
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin