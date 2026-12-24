import C30RSeatSpin.RealizedSubdivision
import integration_tod3.SpinActualOriginalSphericalCollarUsesOneNativeAnnularSpatialChart

/-! Coning a genuine angular triangulation in the original polar Euclidean
cap. The new vertex is the physical origin, and the other coordinates keep
the prescribed angular chart on the boundary, not merely its homotopy class. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Tod4
open scoped Topology BigOperators
noncomputable section
variable {J:Type*} [Fintype J] [DecidableEq J]
abbrev Angle := sphere (0:SpaceModel) 1
abbrev CapBall := closedBall (0:SpaceModel) 1

def coneFace (s:Finset J) : Finset (Option J) :=
  insert none (s.image some)

def coneCells (K:Set (Finset J)) : Set (Finset (Option J)) :=
  {t | ∃ s∈K,t⊆coneFace s}

theorem coneFace_some (s:Finset J) (j:J) : some j∈coneFace s ↔ j∈s := by
  simp [coneFace]

theorem angle_unit (v:Angle) : ‖v.val‖=1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using v.property

def polarDirection (n:Angle) (x:SpaceModel) : Angle := by
  classical
  exact if h:x=0 then n else
    ⟨‖x‖⁻¹ • x,by rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem direction_read (n:Angle) {x:SpaceModel} (hx:x≠0) :
    (polarDirection n x).val=‖x‖⁻¹ • x := by simp [polarDirection,hx]

theorem radial_recovery (n:Angle) (x:SpaceModel) : ‖x‖ • (polarDirection n x).val=x := by
  by_cases z:x=0
  · simp [z]
  · rw [direction_read n z,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr z),one_smul]

theorem direction_continuous (n:Angle) {x:SpaceModel} (hx:x≠0) :
    ContinuousAt (polarDirection n) x := by
  have eq : (fun y=>(polarDirection n y).val)=ᶠ[𝓝 x] fun y=>‖y‖⁻¹ • y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact direction_read n hy
  have valC : ContinuousAt (fun y=>(polarDirection n y).val) x :=
    ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id).congr_of_eventuallyEq eq
  exact tendsto_subtype_rng.mpr valC

theorem direction_of_scaled_angle (n u:Angle) (r:ℝ) (rp:0<r) :
    polarDirection n (r • u.val)=u := by
  have nr:‖r • u.val‖=r:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp,angle_unit,mul_one]
  have nz:r • u.val≠0:=norm_ne_zero_iff.mp (nr.symm ▸ rp.ne')
  apply Subtype.ext
  rw [direction_read n nz,nr,smul_smul,inv_mul_cancel₀ rp.ne',one_smul]

def ballWeights {K:Set (Finset J)} (h:Angle ≃ₜ actualSpinBarycentricUnderlying K) (n:Angle)
    (x:SpaceModel) (j:Option J) : ℝ :=
  match j with
  | none=>1-‖x‖
  | some i=>‖x‖*(h (polarDirection n x)).val i

theorem simplex_coord_bounds {K:Set (Finset J)} (v:actualSpinBarycentricUnderlying K) (j:J) :
    0≤v.val j ∧ v.val j≤1 := by
  obtain ⟨_,_,nn,total,_⟩:=v.property
  exact ⟨nn j,(Finset.single_le_sum (f:=v.val) (fun i _=>nn i) (Finset.mem_univ j)).trans_eq total⟩

theorem weights_member {K:Set (Finset J)} (h:Angle ≃ₜ actualSpinBarycentricUnderlying K) (n:Angle)
    (x:CapBall) : ballWeights h n x.val∈actualSpinBarycentricUnderlying (coneCells K) := by
  let z:=h (polarDirection n x.val)
  obtain ⟨s,hs,nn,total,out⟩:=z.property
  have radius : ‖x.val‖≤1:=by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
  refine ⟨coneFace s,⟨s,hs,Finset.Subset.rfl⟩,?_,?_,?_⟩
  · rintro (_|i)
    · exact sub_nonneg.mpr radius
    · exact mul_nonneg (norm_nonneg _) (nn i)
  · rw [Fintype.sum_option]
    change (1-‖x.val‖) + (∑i,‖x.val‖*z.val i)=1
    rw [←Finset.mul_sum,total,mul_one,sub_add_cancel]
  · rintro (_|i) no
    · exact (no (Finset.mem_insert_self _ _)).elim
    · change ‖x.val‖*z.val i=0
      rw [out i (fun m=>no ((coneFace_some s i).2 m)),mul_zero]

theorem continuous_ball_weights {K:Set (Finset J)} (h:Angle ≃ₜ actualSpinBarycentricUnderlying K) (n:Angle) :
    Continuous (ballWeights h n) := by
  apply continuous_pi
  rintro (_|i)
  · exact continuous_const.sub continuous_norm
  · change Continuous (fun x:SpaceModel=>‖x‖*(h (polarDirection n x)).val i)
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases zx:x=0
    · subst x
      apply Metric.continuousAt_iff.mpr
      intro ε εp
      refine ⟨ε,εp,fun y hy=>?_⟩
      have b:=simplex_coord_bounds (h (polarDirection n y)) i
      have nn:=mul_nonneg (norm_nonneg y) b.1
      have bd : ‖y‖*(h (polarDirection n y)).val i≤‖y‖ :=
        (mul_le_mul_of_nonneg_left b.2 (norm_nonneg y)).trans_eq (mul_one _)
      simpa only [norm_zero,zero_mul,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg nn] using
        (show ‖y‖*(h (polarDirection n y)).val i<ε from bd.trans_lt (by simpa only [dist_zero_right] using hy))
    · exact continuous_norm.continuousAt.mul ((continuous_apply i).continuousAt.comp
        (continuous_subtype_val.continuousAt.comp (h.continuous.continuousAt.comp (direction_continuous n zx))))

#print axioms weights_member
#print axioms continuous_ball_weights
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin