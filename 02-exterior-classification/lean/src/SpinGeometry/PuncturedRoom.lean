import C30RSeatSpin.CapRankedLinks
import Mathlib.Topology.Homotopy.Contractible

/-! Exact polar coordinates on a genuine punctured 3-dimensional chart ball.
No simply connected link or manifold triangulation is used to prove its
simple connectivity. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology Tod4
open scoped Topology BigOperators
noncomputable section

def puncturedRoom (q:SpaceModel) (r:ℝ) : Set SpaceModel := ball q r ∩ {q}ᶜ

theorem puncturedRoom_ne {q:SpaceModel} {r:ℝ} (x:puncturedRoom q r) : x.val-q≠0 :=
  sub_ne_zero.mpr x.property.2

def roomPolar (q:SpaceModel) (r:ℝ) (x:puncturedRoom q r) : Angle × Ioo (0:ℝ) r :=
  let v:=x.val-q
  let vp:0<‖v‖:=norm_pos_iff.mpr (puncturedRoom_ne x)
  (⟨‖v‖⁻¹ • v,by
     rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr vp.le),inv_mul_cancel₀ vp.ne']⟩,
   ⟨‖v‖,vp,by simpa only [Metric.mem_ball,dist_eq_norm] using x.property.1⟩)

def roomFromPolar (q:SpaceModel) (r:ℝ) (w:Angle × Ioo (0:ℝ) r) : puncturedRoom q r :=
  ⟨q+w.2.val • w.1.val,by
    have n:‖w.2.val • w.1.val‖=w.2.val := by rw [norm_smul,Real.norm_of_nonneg w.2.property.1.le,angle_unit,mul_one]
    refine ⟨?_,?_⟩
    · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,n];exact w.2.property.2
    · change q+w.2.val • w.1.val≠q
      intro eq
      have z:w.2.val • w.1.val=0:=add_left_cancel (eq.trans (add_zero q).symm)
      rw [z,norm_zero] at n
      exact w.2.property.1.ne n⟩

def genuinePuncturedBallPolar (q:SpaceModel) (r:ℝ) : puncturedRoom q r ≃ₜ Angle × Ioo (0:ℝ) r where
  toFun:=roomPolar q r
  invFun:=roomFromPolar q r
  left_inv x:=by
    apply Subtype.ext
    change q+‖x.val-q‖ • (‖x.val-q‖⁻¹ • (x.val-q))=x.val
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (puncturedRoom_ne x)),one_smul]
    abel
  right_inv w:=by
    have n:‖w.2.val • w.1.val‖=w.2.val:=by rw [norm_smul,Real.norm_of_nonneg w.2.property.1.le,angle_unit,mul_one]
    apply Prod.ext
    · apply Subtype.ext
      change ‖q+w.2.val • w.1.val-q‖⁻¹ • (q+w.2.val • w.1.val-q)=w.1.val
      rw [add_sub_cancel_left,n,smul_smul,inv_mul_cancel₀ w.2.property.1.ne',one_smul]
    · apply Subtype.ext
      change ‖q+w.2.val • w.1.val-q‖=w.2.val
      rw [add_sub_cancel_left,n]
  continuous_toFun:=by
    have cv:Continuous (fun x:puncturedRoom q r=>x.val-q):=continuous_subtype_val.sub continuous_const
    apply Continuous.prodMk
    · exact ((cv.norm.inv₀ (fun x=>norm_ne_zero_iff.mpr (puncturedRoom_ne x))).smul cv).subtype_mk _
    · exact cv.norm.subtype_mk _
  continuous_invFun:=by
    apply Continuous.subtype_mk
    exact continuous_const.add ((continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst))

theorem actual_native_punctured_three_ball_is_locally_path_and_simply_connected (q:SpaceModel) (r:ℝ) (rp:0<r) :
    LocallyPathConnectedSpace (puncturedRoom q r) ∧ SimplyConnectedSpace (puncturedRoom q r) := by
  letI : Fact (Module.finrank ℝ SpaceModel=2+1):=⟨by simp [SpaceModel]⟩
  let n:Angle:=⟨endUnitAxis 0,by simpa only [Metric.mem_sphere,dist_zero_right] using Recovery.actual_recovery_end_axis_norm 0⟩
  letI : SimplyConnectedSpace Angle:=
    actual_spin_simple_connectivity_of_the_true_angular_sphere_with_its_two_real_stereographic_windows 2 (by decide) n
  letI : ContractibleSpace (Ioo (0:ℝ) r):=(convex_Ioo (0:ℝ) r).contractibleSpace ⟨r/2,half_pos rp,half_lt_self rp⟩
  obtain ⟨hr⟩:=ContractibleSpace.hequiv (Ioo (0:ℝ) r) Unit
  let e:=((ContinuousMap.HomotopyEquiv.refl Angle).prodCongr hr).trans (Homeomorph.prodUnique Angle Unit).toHomotopyEquiv
  exact ⟨(isOpen_ball.inter isClosed_singleton.isOpen_compl).locallyPathConnectedSpace,
    ((genuinePuncturedBallPolar q r).toHomotopyEquiv.trans e).simplyConnectedSpace⟩

theorem continuous_retract_preserves_both_required_vertex_connections
    {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (i:Y→X) (r:X→Y) (ci:Continuous i) (cr:Continuous r) (inv:LeftInverse r i) :
    LocallyPathConnectedSpace Y ∧ SimplyConnectedSpace Y := by
  have rid:r ∘ i=id:=funext inv
  have qr:IsQuotientMap r:=IsQuotientMap.of_comp ci cr (rid ▸ IsQuotientMap.id)
  refine ⟨qr.locallyPathConnectedSpace,simply_connected_iff_paths_homotopic'.mpr ⟨?_,?_⟩⟩
  · refine ⟨Nonempty.map r inferInstance,?_⟩
    intro x y
    have join:Joined (r (i x)) (r (i y)):=(PathConnectedSpace.joined (i x) (i y)).map cr
    rwa [inv x,inv y] at join
  · intro x y P Q
    have H := (SimplyConnectedSpace.paths_homotopic (P.map ci) (Q.map ci)).map (⟨r,cr⟩:C(X,Y))
    have HP (p:Path x y) : ((p.map ci).map cr).cast (inv x).symm (inv y).symm=p := by
      ext t
      exact inv (p t)
    simpa only [HP] using H.pathCast (inv x).symm (inv y).symm

#print axioms actual_native_punctured_three_ball_is_locally_path_and_simply_connected
#print axioms continuous_retract_preserves_both_required_vertex_connections
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin