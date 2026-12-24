import C30RSeatSpin.OriginalPhysicalTheConvexDiskModelHasItsExactRadialHomeomorphismWithBothInteriorAndCircleR2
import C30RSeatSpin.OriginalPhysicalTheSameCompactAngularSurfaceHasOneEmbeddedGraphAndAllOfItsExactRegularPolygonAttachments

namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Metric
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "Udisk" => closedBall (0:ℂ) 1
local notation "Ucircle" => sphere (0:ℂ) 1
local notation "E" => OriginalNativeAnglePlane

structure ActualOriginalRoundAngularCell {X : Type*} [TopologicalSpace X] (W : Set X) where
  disk : Udisk ≃ₜ closure W
  exactInterior : ∀x : Udisk,x.val∈ball (0:ℂ) 1 ↔ (disk x).val∈W
  exactFrontier : ∀x : Udisk,x.val∈Ucircle ↔ (disk x).val∈frontier W

theorem ActualOriginalRegularAngularCell.the_same_original_cell_has_its_own_round_disk_with_its_exact_physical_frontier
    {X : Type*} [TopologicalSpace X] {W : Set X} (P : ActualOriginalRegularAngularCell W) :
    Nonempty (ActualOriginalRoundAngularCell W) := by
  let a := P.horizontalStart
  let b := P.horizontalEnd
  let l := P.leftPinch
  let r := P.rightPinch
  let w := originalPlanarVerticalModelWidth a b l r
  let K := originalActualConvexVerticalPolygon a b l r
  have wc : Continuous w := by
    change Continuous (fun t : ℝ=>min (if l then t-a else b-a) (if r then b-t else b-a))
    apply Continuous.min
    · split_ifs <;> fun_prop
    · split_ifs <;> fun_prop
  have ab : a<b := P.realWidth
  let x := (a+b)/2
  have xInside : x∈Ioo a b := by
    dsimp [x]
    exact ⟨by linarith,by linarith⟩
  have pw : 0<w x := by
    change 0<min (if l then x-a else b-a) (if r then b-x else b-a)
    apply lt_min
    · split_ifs <;> exact sub_pos.mpr (by linarith [xInside.1,xInside.2])
    · split_ifs <;> exact sub_pos.mpr (by linarith [xInside.1,xInside.2])
  let p : E := (x,w x/2)
  have cp : p∈interior K := by
    change p∈interior {z : E | z.1∈Icc a b ∧ 0≤z.2 ∧ z.2≤w z.1}
    rw [the_interior_of_the_original_closed_planar_strip_is_exactly_its_strict_vertical_band a b (fun _=>0) w continuous_const wc]
    exact ⟨xInside,by change 0<w x/2; linarith,by change w x/2<w x; linarith⟩
  obtain ⟨F,inner,outer⟩ :=
    the_exact_convex_disk_keeps_the_same_physical_centre_and_round_boundary_in_the_original_plane
      K P.compactModel P.convexModel cp
  exact ⟨⟨F.trans P.model,fun z=>(inner z).trans (P.exactInterior (F z)),
    fun z=>(outer z).trans (P.exactFrontier (F z))⟩⟩

theorem around_each_point_of_the_true_round_circle_there_is_a_continuous_injective_real_angular_arc
    (p : ℂ) (hp : p∈Ucircle) :
    ∃ f : ℝ→ℂ,Continuous f ∧ Injective f ∧ f 0=p ∧ ∀t,f t∈Ucircle := by
  have np : ‖p‖=1 := by
    simpa only [mem_sphere,dist_zero_right] using hp
  have pz : p≠0 := by
    intro h
    rw [h,norm_zero] at np
    exact zero_ne_one np
  let a (t : ℝ) : ℂ := 1+(t:ℂ)*Complex.I
  have ar (t : ℝ) : (a t).re=1 := by simp [a,Complex.mul_re]
  have ai (t : ℝ) : (a t).im=t := by simp [a,Complex.mul_im]
  have az (t : ℝ) : a t≠0 := by
    intro h
    have eq := congrArg Complex.re h
    rw [ar,Complex.zero_re] at eq
    exact one_ne_zero eq
  have ac : Continuous a := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  let b (t : ℝ) := ‖a t‖⁻¹ • a t
  have bc : Continuous b := ((continuous_norm.comp ac).inv₀
    (fun t=>(norm_pos_iff.mpr (az t)).ne')).smul ac
  have oneNorm (t : ℝ) : ‖b t‖=1 := by
    change ‖‖a t‖⁻¹ • a t‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr (az t)).ne'
  have b0 : b 0=1 := by
    have a0 : a 0=1 := by simp [a]
    simp [b,a0]
  have br (t : ℝ) : (b t).re=‖a t‖⁻¹ := by
    change (‖a t‖⁻¹ • a t).re=_
    rw [Complex.smul_re,ar]
    change ‖a t‖⁻¹ * 1=‖a t‖⁻¹
    exact mul_one _
  have bi (t : ℝ) : (b t).im=‖a t‖⁻¹*t := by
    change (‖a t‖⁻¹ • a t).im=_
    rw [Complex.smul_im,ai]
    rfl
  have bInj : Injective b := by
    intro t u eq
    have r := congrArg Complex.re eq
    have i := congrArg Complex.im eq
    rw [br,br] at r
    rw [bi,bi,r] at i
    exact mul_left_cancel₀ (inv_ne_zero (norm_pos_iff.mpr (az u)).ne') i
  let f (t : ℝ) := p*b t
  refine ⟨f,continuous_const.mul bc,fun _ _ eq=>bInj (mul_left_cancel₀ pz eq),by simp [f,b0],?_⟩
  intro t
  rw [mem_sphere,dist_zero_right]
  change ‖p*b t‖=1
  rw [norm_mul,np,oneNorm,mul_one]

theorem ActualOriginalRoundAngularCell.each_true_boundary_point_of_that_same_angular_cell_has_its_own_injective_physical_boundary_arc
    {X : Type*} [TopologicalSpace X] {W : Set X} (D : ActualOriginalRoundAngularCell W)
    {q : X} (hq : q∈frontier W) :
    ∃ f : ℝ→X,Continuous f ∧ Injective f ∧ f 0=q ∧ ∀t,f t∈frontier W := by
  let y : closure W := ⟨q,hq.1⟩
  let p := D.disk.symm y
  have eq : D.disk p=y := D.disk.apply_symm_apply y
  have xp : p.val∈Ucircle := (D.exactFrontier p).2 (by rwa [eq])
  obtain ⟨g,gc,gi,g0,rs⟩ := around_each_point_of_the_true_round_circle_there_is_a_continuous_injective_real_angular_arc p.val xp
  let lift (t : ℝ) : Udisk := ⟨g t,sphere_subset_closedBall (rs t)⟩
  have lc : Continuous lift := gc.subtype_mk _
  let f (t : ℝ) := (D.disk (lift t)).val
  have fp : lift 0=p := Subtype.ext g0
  refine ⟨f,continuous_subtype_val.comp (D.disk.continuous.comp lc),?_ ,?_ ,?_⟩
  · intro s t st
    exact gi (congrArg Subtype.val (D.disk.injective (Subtype.ext st)))
  · change (D.disk (lift 0)).val=q
    rw [fp,eq]
  · exact fun t=>(D.exactFrontier (lift t)).1 (rs t)

#print axioms ActualOriginalRegularAngularCell.the_same_original_cell_has_its_own_round_disk_with_its_exact_physical_frontier
#print axioms around_each_point_of_the_true_round_circle_there_is_a_continuous_injective_real_angular_arc
#print axioms ActualOriginalRoundAngularCell.each_true_boundary_point_of_that_same_angular_cell_has_its_own_injective_physical_boundary_arc
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
