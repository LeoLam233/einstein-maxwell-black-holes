import C30RSeatSpin.OriginalPhysicalTheSameModTwoAngularFillingsRemoveTheTrueCollarSpinSignMonodromyR2
import C30RSeatSpin.OriginalPhysicalTheSameMeasuredAngularDirectionsHaveOneFiniteWeightedNativeWriterWithTheirOwnExactVelocityR4

/-! The orientation sign belongs to the actual smooth angular atlas.
It is made from the genuine derivative determinant; its sign cover
comes from those exact transition germs. The already proved simply
connected carrier, not the differentiability of its sphere marking,
removes its degree-one sign monodromy. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Topology Metric IsManifold
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ang" => OriginalNativeAnglePlane
local notation "Jℝ" => 𝓘(ℝ,OriginalNativeAnglePlane)

def actualNativeAngularTwoColumnDet (T : Ang→L[ℝ]Ang) : ℝ :=
  (T (1,0)).1*(T (0,1)).2-(T (1,0)).2*(T (0,1)).1

theorem actual_native_angular_two_column_determinant_is_continuous :
    Continuous actualNativeAngularTwoColumnDet := by
  unfold actualNativeAngularTwoColumnDet
  fun_prop

theorem actual_native_angular_two_column_determinant_composes (A B : Ang→L[ℝ]Ang) :
    actualNativeAngularTwoColumnDet (B.comp A) =
      actualNativeAngularTwoColumnDet B * actualNativeAngularTwoColumnDet A := by
  have e (v : Ang) : v=v.1 • ((1,0):Ang)+v.2 • ((0,1):Ang) := by ext <;> simp
  have h (v : Ang) : B v=v.1 • B (1,0)+v.2 • B (0,1) := by
    conv_lhs => rw [e v]
    rw [map_add,map_smul,map_smul]
  have f (r : ℝ) (w : Ang) : (r•w).1=r*w.1 := rfl
  have g (r : ℝ) (w : Ang) : (r•w).2=r*w.2 := rfl
  simp only [actualNativeAngularTwoColumnDet,ContinuousLinearMap.comp_apply,h (A (1,0)),h (A (0,1)),
    Prod.fst_add,Prod.snd_add,f,g]
  ring

section
variable {X : Type*} [TopologicalSpace X] [ChartedSpace Ang X] [IsManifold Jℝ ∞ X]

theorem the_actual_two_angular_charts_have_their_native_smooth_transition_on_the_whole_original_overlap
    (p q : X) :
    ContDiffOn ℝ ∞ ((chartAt Ang q) ∘ (chartAt Ang p).symm)
      ((chartAt Ang p).target ∩ (chartAt Ang p).symm ⁻¹' (chartAt Ang q).source) := by
  let e := chartAt Ang p
  let f := chartAt Ang q
  have h := (Jℝ).contDiffOn_extendCoordChange
    (chart_mem_maximalAtlas (I:=Jℝ) (n:=∞) p) (chart_mem_maximalAtlas (I:=Jℝ) (n:=∞) q)
  change ContDiffOn ℝ ∞ (f ∘ e.symm) (e.target∩e.symm ⁻¹' f.source)
  refine h.mono ?_
  intro y hy
  change y∈((Jℝ).extendCoordChange e f).source
  rw [(Jℝ).extendCoordChange_source]
  exact ⟨y,hy,rfl⟩

def actualNativeAngularRechartDerivative (i j x : X) : Ang→L[ℝ]Ang :=
  fderiv ℝ ((chartAt Ang j) ∘ (chartAt Ang i).symm) (chartAt Ang i x)

def actualNativeAngularRechartDet (i j x : X) : ℝ :=
  actualNativeAngularTwoColumnDet (actualNativeAngularRechartDerivative i j x)

theorem actual_native_angular_rechart_derivative_is_its_own_identity_in_the_same_chart
    (i x : X) (h : x∈(chartAt Ang i).source) :
    actualNativeAngularRechartDerivative i i x=ContinuousLinearMap.id ℝ Ang := by
  let e := chartAt Ang i
  have g : (e ∘ e.symm)=ᶠ[𝓝 (e x)] (id : Ang→Ang) :=
    (e.open_target.eventually_mem (e.map_source h)).mono (fun y hy=>e.right_inv hy)
  exact g.fderiv_eq.trans (hasFDerivAt_id (e x)).fderiv

theorem actual_native_angular_derivatives_compose_on_the_same_true_triple_intersection
    (i j k x : X) (hi : x∈(chartAt Ang i).source) (hj : x∈(chartAt Ang j).source)
    (hk : x∈(chartAt Ang k).source) :
    actualNativeAngularRechartDerivative i k x =
      (actualNativeAngularRechartDerivative j k x).comp (actualNativeAngularRechartDerivative i j x) := by
  let a := chartAt Ang i
  let b := chartAt Ang j
  let c := chartAt Ang k
  let O := a.target∩a.symm ⁻¹' b.source
  let P := b.target∩b.symm ⁻¹' c.source
  have Oo : IsOpen O := a.symm.continuousOn.isOpen_inter_preimage a.open_target b.open_source
  have Po : IsOpen P := b.symm.continuousOn.isOpen_inter_preimage b.open_target c.open_source
  have inO : a x∈O := ⟨a.map_source hi,by simpa only [mem_preimage,a.left_inv hi] using hj⟩
  have inP : b x∈P := ⟨b.map_source hj,by simpa only [mem_preimage,b.left_inv hj] using hk⟩
  have d₁ := ((the_actual_two_angular_charts_have_their_native_smooth_transition_on_the_whole_original_overlap i j).contDiffAt
    (Oo.mem_nhds inO)).differentiableAt (by simp)
  have d₂ : DifferentiableAt ℝ (c ∘ b.symm) ((b ∘ a.symm) (a x)) := by
    rw [Function.comp_apply,a.left_inv hi]
    exact ((the_actual_two_angular_charts_have_their_native_smooth_transition_on_the_whole_original_overlap j k).contDiffAt
      (Po.mem_nhds inP)).differentiableAt (by simp)
  have eq : ((c ∘ b.symm) ∘ (b ∘ a.symm))=ᶠ[𝓝 (a x)] (c ∘ a.symm) := by
    filter_upwards [Oo.eventually_mem inO] with y hy
    change c (b.symm (b (a.symm y)))=c (a.symm y)
    rw [b.left_inv hy.2]
  have f := ((d₂.hasFDerivAt.comp (a x) d₁.hasFDerivAt).congr_of_eventuallyEq eq.symm).fderiv
  simpa only [actualNativeAngularRechartDerivative,Function.comp_apply,a.left_inv hi] using f

theorem actual_native_angular_rechart_determinant_is_nonzero_in_its_real_overlap
    (i j x : X) (hi : x∈(chartAt Ang i).source) (hj : x∈(chartAt Ang j).source) :
    actualNativeAngularRechartDet i j x≠0 := by
  have h := actual_native_angular_derivatives_compose_on_the_same_true_triple_intersection i j i x hi hj hi
  have t := congrArg actualNativeAngularTwoColumnDet h
  rw [actual_native_angular_rechart_derivative_is_its_own_identity_in_the_same_chart i x hi,
    actual_native_angular_two_column_determinant_composes] at t
  have e : actualNativeAngularTwoColumnDet (ContinuousLinearMap.id ℝ Ang)=1 := by
    norm_num [actualNativeAngularTwoColumnDet]
  rw [e] at t
  intro no
  change actualNativeAngularTwoColumnDet (actualNativeAngularRechartDerivative i j x)=0 at no
  rw [no,mul_zero] at t
  exact one_ne_zero t

theorem actual_native_angular_rechart_determinant_is_continuous_at_every_true_overlap_point
    (i j x : X) (hi : x∈(chartAt Ang i).source) (hj : x∈(chartAt Ang j).source) :
    ContinuousAt (actualNativeAngularRechartDet i j) x := by
  let e := chartAt Ang i
  let f := chartAt Ang j
  let P := e.target∩e.symm ⁻¹' f.source
  have Po : IsOpen P := e.symm.continuousOn.isOpen_inter_preimage e.open_target f.open_source
  have px : e x∈P := ⟨e.map_source hi,by simpa only [mem_preimage,e.left_inv hi] using hj⟩
  have der := the_actual_two_angular_charts_have_their_native_smooth_transition_on_the_whole_original_overlap i j
  have c := der.continuousOn_fderiv_of_isOpen Po (by simp : (1:ℕ∞ω)≤∞)
  exact actual_native_angular_two_column_determinant_is_continuous.continuousAt.comp
    (((c _ px).continuousAt (Po.mem_nhds px)).comp (e.continuousAt hi))

private def angularRealHand (a : ZMod 2) : ℝ := if a=0 then 1 else -1

private theorem angularRealHand_unit (a : ZMod 2) : angularRealHand a*angularRealHand a=1 := by
  by_cases h : a=0 <;> norm_num [angularRealHand,h]

private theorem angularRealHand_mul (a b : ZMod 2) : angularRealHand (a+b)=angularRealHand a*angularRealHand b := by
  have e : ∀v:ZMod 2,v=0∨v=1 := by decide
  rcases e a with h|h <;> rcases e b with k|k <;> rw [h,k] <;>
    simp only [show (1:ZMod 2)+1=0 by decide,zero_add,add_zero] <;>
    norm_num [angularRealHand,show (1:ZMod 2)≠0 by decide]

theorem the_true_simply_connected_angular_carrier_orients_the_same_native_differential_atlas_by_its_actual_locally_constant_hands
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X] (base : X) :
    ∃ ε : X→X→ℝ,
      (∀i x,ε i x*ε i x=1) ∧
      (∀i x,x∈(chartAt Ang i).source→ε i=ᶠ[𝓝 x] fun _=>ε i x) ∧
      ∀ i j x,x∈(chartAt Ang i).source→x∈(chartAt Ang j).source→
        0 < ε j x*(actualNativeAngularRechartDet i j x*ε i x) := by
  classical
  let D := actualNativeAngularRechartDet (X:=X)
  let s (i j x : X) : ZMod 2 := if 0<D i j x then 0 else 1
  let A : ActualSignCocycleCover X := {
    U := fun i=>(chartAt Ang i).source
    open_U := fun i=>(chartAt Ang i).open_source
    mem_U := mem_chart_source Ang
    sign := s
    localSign := by
      intro i j x h
      have ct := actual_native_angular_rechart_determinant_is_continuous_at_every_true_overlap_point i j x h.1 h.2
      by_cases p : 0<D i j x
      · have t : ∀ᶠ w in 𝓝 x,0<D i j w := ct (Ioi_mem_nhds p)
        filter_upwards [t] with w hw
        simp [s,p,hw]
      · have negative : D i j x<0 :=
          lt_of_le_of_ne (le_of_not_gt p) (actual_native_angular_rechart_determinant_is_nonzero_in_its_real_overlap i j x h.1 h.2)
        have t : ∀ᶠ w in 𝓝 x,D i j w<0 := ct (Iio_mem_nhds negative)
        filter_upwards [t] with w hw
        simp [s,p,not_lt_of_ge hw.le]
    self := by
      intro i x h
      change (if 0<actualNativeAngularTwoColumnDet (actualNativeAngularRechartDerivative i i x) then (0:ZMod 2) else 1)=0
      rw [actual_native_angular_rechart_derivative_is_its_own_identity_in_the_same_chart i x h]
      norm_num [actualNativeAngularTwoColumnDet]
    cycle := by
      intro i j k x hi hj hk
      have h : D i k x=D j k x*D i j x := by
        change actualNativeAngularTwoColumnDet (actualNativeAngularRechartDerivative i k x)=_
        rw [actual_native_angular_derivatives_compose_on_the_same_true_triple_intersection i j k x hi hj hk,
          actual_native_angular_two_column_determinant_composes]
        rfl
      have ni : D i j x≠0 := actual_native_angular_rechart_determinant_is_nonzero_in_its_real_overlap i j x hi hj
      have nj : D j k x≠0 := actual_native_angular_rechart_determinant_is_nonzero_in_its_real_overlap j k x hj hk
      rcases lt_or_gt_of_ne ni with a|a <;> rcases lt_or_gt_of_ne nj with b|b
      · simp only [s,h,if_neg (not_lt_of_ge a.le),if_neg (not_lt_of_ge b.le),
          if_pos (mul_pos_of_neg_of_neg b a),show (1:ZMod 2)+1=0 by decide]
      · simp only [s,h,if_neg (not_lt_of_ge a.le),if_pos b,
          if_neg (not_lt_of_ge (mul_neg_of_pos_of_neg b a).le),add_zero]
      · simp only [s,h,if_pos a,if_neg (not_lt_of_ge b.le),
          if_neg (not_lt_of_ge (mul_neg_of_neg_of_pos b a).le),zero_add]
      · simp only [s,h,if_pos a,if_pos b,if_pos (mul_pos b a),zero_add] }
  obtain ⟨g,locality,gauge⟩ := actual_spherical_seam_signs_gauge_off A base
  let ε (i x : X) := angularRealHand (g i x)
  refine ⟨ε,fun _ _=>angularRealHand_unit _,?_,?_⟩
  · intro i x hx
    filter_upwards [locality i x hx] with y hy
    exact congrArg angularRealHand hy
  · intro i j x hi hj
    have h := gauge i j x ⟨hi,hj⟩
    change g j x-g i x=s i j x at h
    have hh : g j x=g i x+s i j x := by rw [←h]; abel
    change 0<angularRealHand (g j x)*(D i j x*angularRealHand (g i x))
    rw [hh,angularRealHand_mul]
    have alg : angularRealHand (g i x)*angularRealHand (s i j x)*(D i j x*angularRealHand (g i x))=
        (angularRealHand (g i x)*angularRealHand (g i x))*(angularRealHand (s i j x)*D i j x) := by ring
    rw [alg,angularRealHand_unit,one_mul]
    have ni : D i j x≠0 := actual_native_angular_rechart_determinant_is_nonzero_in_its_real_overlap i j x hi hj
    rcases lt_or_gt_of_ne ni with q|q
    · simp only [s,if_neg (not_lt_of_ge q.le),angularRealHand,if_neg (show (1:ZMod 2)≠0 by decide),neg_one_mul]
      exact neg_pos.mpr q
    · simp [s,angularRealHand,q]

#print axioms the_actual_two_angular_charts_have_their_native_smooth_transition_on_the_whole_original_overlap
#print axioms the_true_simply_connected_angular_carrier_orients_the_same_native_differential_atlas_by_its_actual_locally_constant_hands
end
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
