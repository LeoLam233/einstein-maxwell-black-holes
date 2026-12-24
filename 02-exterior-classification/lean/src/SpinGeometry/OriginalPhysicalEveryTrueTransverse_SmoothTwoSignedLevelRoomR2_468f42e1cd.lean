import C30RSeatSpin.OriginalPhysicalEveryComplementaryFaceOfTheSameFiniteAngularContoursLiesInOneGenuinePlanarRoomR2
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Actual local sectors at a crossing of two original angular contours.
The two coordinates are the actual signed squared radii in the two old
chart discs. No angular point, direction, or continuum chamber is replaced.
The right direction is paid by the radial variation of the old physical
circle; its genuine tangent pays the other direction by transversality. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000

local notation "E" => OriginalNativeAnglePlane

private theorem actual_angular_two_native_rows_are_bijective
    (F G : E→L[ℝ]ℝ) (u w : E) (a : F u≠0) (b : G u=0) (c : G w≠0) :
    Function.Bijective (F.prod G) := by
  let v : E := (F u)⁻¹ • u
  let z : E := (G w)⁻¹ • w
  let t : E := z-(F z) • v
  have Fv : F v=1 := by simp [v,a]
  have Gv : G v=0 := by simp [v,b]
  have Gz : G z=1 := by simp [z,c]
  have Ft : F t=0 := by simp [t,Fv]
  have Gt : G t=1 := by simp [t,Gv,Gz]
  have surj : Function.Surjective (F.prod G) := by
    intro y
    refine ⟨y.1 • v+y.2 • t,Prod.ext ?_ ?_⟩
    · change F (y.1 • v+y.2 • t)=y.1
      simp [map_add,Fv,Ft]
    · change G (y.1 • v+y.2 • t)=y.2
      simp [map_add,Gv,Gt]
  exact ⟨(LinearMap.injective_iff_surjective (f:=(F.prod G).toLinearMap)).2 surj,surj⟩

private theorem actual_native_angular_radial_derivative_on_its_own_column
    (c y : E) (g : E→ℝ) (R : ℝ) (read : g=fun z=>originalAngularDiscRadiusSq c z-R)
    (m : originalAngularDiscRadiusSq c y=R) :
    fderiv ℝ g y (y-c)=2*R := by
  let p (s : ℝ) : E := y+s • (y-c)
  have A : HasDerivAt p (y-c) 0 := by
    unfold p
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (y-c)).const_add y
  have sm : DifferentiableAt ℝ g y := by rw [read]; unfold originalAngularDiscRadiusSq; fun_prop
  have at0 : p 0=y := by simp [p]
  have D : HasDerivAt (g ∘ p) (fderiv ℝ g y (y-c)) 0 :=
    sm.hasFDerivAt.comp_hasDerivAt_of_eq 0 A at0.symm
  have eq : g ∘ p=(fun s : ℝ=>(1+s)^2*R-R) := by
    funext s
    rw [Function.comp_apply,read,←m]
    unfold originalAngularDiscRadiusSq p
    change (y.1+s*(y.1-c.1)-c.1)^2+(y.2+s*(y.2-c.2)-c.2)^2-((y.1-c.1)^2+(y.2-c.2)^2)=
      (1+s)^2*((y.1-c.1)^2+(y.2-c.2)^2)-((y.1-c.1)^2+(y.2-c.2)^2)
    ring
  have D' : HasDerivAt (g ∘ p) (2*R) 0 := by
    rw [eq]
    have h₁ : HasDerivAt (fun s : ℝ=>1+s) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add 1
    convert (((h₁.pow 2).mul_const R).sub_const R) using 1 <;> simp
  exact D.unique D'

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ,E) ∞ X]

theorem the_same_two_transverse_actual_angular_contours_have_one_native_smooth_coordinate_room_by_their_own_signed_levels
    (A B : ActualOriginalNativeAngularDiscSeed X)
    (na : A.chart=chartAt E A.center) (nb : B.chart=chartAt E B.center)
    (a b u v : ℝ) (a₀ : 0<a) (aB : a≤A.limit) (b₀ : 0<b) (bB : b≤B.limit)
    (meeting : A.realCircle a u=B.realCircle b v)
    (crossing : deriv (angularDiscReadsAlongNativeContour A B b) v≠0) :
    let x := B.realCircle b v
    let y := B.chart x
    let f : E→E := fun w=>
      (originalAngularDiscRadiusSq (A.chart A.center) (A.chart (B.chart.symm w))-a^2,
        originalAngularDiscRadiusSq (B.chart B.center) w-b^2)
    ∃ e : OpenPartialHomeomorph E E,
      y∈e.source ∧ e y=0 ∧ (e : E→E)=f ∧
      e.source⊆B.chart.target ∩ B.chart.symm ⁻¹' A.chart.source ∧ ContDiffAt ℝ ∞ e.symm 0 := by
  intro x y f
  let D := B.chart.target∩B.chart.symm ⁻¹' A.chart.source
  have xb := (B.same_real_circle_stays_in_its_chart_and_reads_its_native_columns b₀.le bB v).1
  have xa : x∈A.chart.source := by
    change B.realCircle b v∈A.chart.source
    rw [←meeting]
    exact (A.same_real_circle_stays_in_its_chart_and_reads_its_native_columns a₀.le aB u).1
  have inv : B.chart.symm y=x := B.chart.left_inv xb
  have own : y∈D := ⟨B.chart.map_source xb,by change B.chart.symm y∈A.chart.source; rwa [inv]⟩
  have op : IsOpen D := B.chart.continuousOn_symm.isOpen_inter_preimage B.chart.open_target A.chart.open_source
  have C : ContDiffAt ℝ ∞ (A.chart ∘ B.chart.symm) y := by
    apply ContDiffOn.contDiffAt _ (op.mem_nhds own)
    unfold D
    rw [nb,na]
    exact original_actual_angular_chart_changes_are_smooth_in_their_own_native_two_coordinates _ _
  let L (w : E) := originalAngularDiscRadiusSq (A.chart A.center) (A.chart (B.chart.symm w))-a^2
  let G (w : E) := originalAngularDiscRadiusSq (B.chart B.center) w-b^2
  have sm₁ : ContDiffAt ℝ ∞ L y := by
    change ContDiffAt ℝ ∞ ((fun z => originalAngularDiscRadiusSq (A.chart A.center) z-a^2) ∘ (A.chart ∘ B.chart.symm)) y
    apply ContDiffAt.comp y _ C
    unfold originalAngularDiscRadiusSq
    fun_prop
  have sm₂ : ContDiffAt ℝ ∞ G y := by
    unfold G originalAngularDiscRadiusSq
    fun_prop
  have sm : ContDiffAt ℝ ∞ f y := sm₁.prodMk sm₂
  let v₂ : E := (-b*Real.sin v,b*Real.cos v)
  have jet := (B.same_original_circle_angular_derivative_is_nonzero_and_has_zero_radial_read b₀ bB v).1
  have coords : B.chart ∘ B.realCircle b=B.realCircleColumn b :=
    funext fun t=>(B.same_real_circle_stays_in_its_chart_and_reads_its_native_columns b₀.le bB t).2
  have jet' : HasDerivAt (B.realCircleColumn b) v₂ v := by
    rw [←coords]
    exact jet
  have cy : B.realCircleColumn b v=y :=
    ((B.same_real_circle_stays_in_its_chart_and_reads_its_native_columns b₀.le bB v).2).symm
  have Ljet : HasDerivAt (L ∘ B.realCircleColumn b) (fderiv ℝ L y v₂) v :=
    (sm₁.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq v jet' cy.symm
  have nonzero : fderiv ℝ L y v₂≠0 := by
    have localRead : (L ∘ B.realCircleColumn b)=(fun t=>angularDiscReadsAlongNativeContour A B b t-a^2) := rfl
    rw [localRead] at Ljet
    have H := Ljet.add_const (a^2)
    have same : (fun t=>angularDiscReadsAlongNativeContour A B b t-a^2+a^2)=
        angularDiscReadsAlongNativeContour A B b := funext fun _=>sub_add_cancel _ _
    rw [same] at H
    rw [←H.deriv]
    exact crossing
  have Gjet : HasDerivAt (G ∘ B.realCircleColumn b) (fderiv ℝ G y v₂) v :=
    (sm₂.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq v jet' cy.symm
  have Gzero : fderiv ℝ G y v₂=0 := by
    have e : (G ∘ B.realCircleColumn b)=(fun _ : ℝ=>0) := by
      funext t
      change originalAngularDiscRadiusSq (B.chart B.center) (B.realCircleColumn b t)-b^2=0
      rw [B.realCircleColumn_radius,sub_self]
    rw [e] at Gjet
    exact Gjet.unique (hasDerivAt_const _ _)
  let c := B.chart B.center
  have m : originalAngularDiscRadiusSq c y=b^2 :=
    B.each_true_circle_point_reads_the_same_squared_radial_coordinate b₀.le bB v
  have Gw : fderiv ℝ G y (y-c)≠0 := by
    rw [actual_native_angular_radial_derivative_on_its_own_column c y G (b^2) rfl m]
    positivity
  let P := (fderiv ℝ L y).prod (fderiv ℝ G y)
  have bij : Function.Bijective P := actual_angular_two_native_rows_are_bijective _ _ _ _ nonzero Gzero Gw
  let T := ContinuousLinearEquiv.ofBijective P
    (LinearMap.ker_eq_bot.mpr bij.1) (LinearMap.range_eq_top.mpr bij.2)
  have J : HasFDerivAt f (T : E→L[ℝ]E) y := by
    change HasFDerivAt f P y
    exact ((sm₁.differentiableAt (by simp)).hasFDerivAt).prodMk
      ((sm₂.differentiableAt (by simp)).hasFDerivAt)
  have e0 : f y=0 := by
    apply Prod.ext
    · change originalAngularDiscRadiusSq (A.chart A.center) (A.chart (B.chart.symm y))-a^2=0
      rw [inv]
      change originalAngularDiscRadiusSq (A.chart A.center) (A.chart (B.realCircle b v))-a^2=0
      rw [←meeting,A.each_true_circle_point_reads_the_same_squared_radial_coordinate a₀.le aB u,sub_self]
    · exact sub_eq_zero.mpr m
  let d := sm.toOpenPartialHomeomorph f J (by simp)
  let e := d.restr D
  have dY : y∈d.source := sm.mem_toOpenPartialHomeomorph_source J (by simp)
  have es : e.source=d.source∩D := d.restr_source' _ op
  refine ⟨e,by rw [es]; exact ⟨dY,own⟩,e0,rfl,by rw [es]; exact inter_subset_right,?_⟩
  have hd := sm.to_localInverse J (by simp)
  rw [e0] at hd
  exact hd

#print axioms the_same_two_transverse_actual_angular_contours_have_one_native_smooth_coordinate_room_by_their_own_signed_levels
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

