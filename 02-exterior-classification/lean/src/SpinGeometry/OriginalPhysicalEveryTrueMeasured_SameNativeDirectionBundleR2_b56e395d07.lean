import C30RSeatSpin.OriginalPhysicalTheSameMeasuredAngularDirectionsHaveOneFiniteWeightedNativeWriterWithTheirOwnExactVelocityR4
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The angle line of a local room takes its own true positive metric
and its own actual chart inverse. Its first two columns are the
pointwise metric orthonormalization of the original coordinate columns.
A fixed sign selects the handedness. No new direction bundle is used. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology Bundle
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ang" => OriginalNativeAnglePlane
local notation "Jℝ" => 𝓘(ℝ,OriginalNativeAnglePlane)

theorem the_true_two_coordinate_columns_of_one_measured_angular_room_supply_an_actual_continuous_orthonormal_pair_with_the_prescribed_sign
    (O : Set Ang) (K : Ang→Ang→L[ℝ] Ang→L[ℝ]ℝ)
    (cts : ∀ u v,ContinuousOn (fun y=>K y u v) O)
    (positive : ∀ y∈O,∀v : Ang,v≠0 → 0<K y v v)
    (symmetric : ∀ y∈O,∀u v:Ang,K y u v=K y v u)
    (s : ℝ) (sunit : s*s=1) :
    ∃ a b : Ang→Ang,
      ContinuousOn a O ∧ ContinuousOn b O ∧
      ∀ y∈O,K y (a y) (a y)=1 ∧ K y (b y) (b y)=1 ∧
        K y (a y) (b y)=0 ∧ K y (b y) (a y)=0 ∧
        0 < s*((a y).1*(b y).2-(a y).2*(b y).1) := by
  let e : Ang := (1,0)
  let f : Ang := (0,1)
  let A (y : Ang) := K y e e
  let B (y : Ang) := K y e f
  let H (y : Ang) := (B y)/(A y)
  let u (y : Ang) := f - H y • e
  have e0 : e ≠ 0 := by intro h; have z := congrArg Prod.fst h; norm_num [e] at z
  have u2 (y : Ang) : (u y).2=1 := by simp [u,f,e]
  have uz (y : Ang) : u y≠0 := by intro h; have z := congrArg Prod.snd h; rw [u2] at z; exact one_ne_zero z
  have aP (y : Ang) (hy : y∈O) : 0<A y := positive y hy e e0
  let D (y : Ang) := K y (u y) (u y)
  have dP (y : Ang) (hy : y∈O) : 0<D y := positive y hy _ (uz y)
  have Ac : ContinuousOn A O := cts e e
  have Bc : ContinuousOn B O := cts e f
  have hc : ContinuousOn H O := Bc.div Ac (fun y hy=>(aP y hy).ne')
  have uc : ContinuousOn u O := continuousOn_const.sub (hc.smul continuousOn_const)
  have Dc : ContinuousOn D O := by
    have eq (y : Ang) : D y =
        K y f f-H y*(K y e f+K y f e)+(H y)^2*K y e e := by
      unfold D u
      simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
      ring
    have cc := ((cts f f).sub (hc.mul ((cts e f).add (cts f e)))).add
      ((hc.pow 2).mul (cts e e))
    exact cc.congr (fun y _=>eq y)
  let c (y : Ang) := Real.sqrt (A y)
  let d (y : Ang) := Real.sqrt (D y)
  have cp (y : Ang) (hy : y∈O) : 0<c y := Real.sqrt_pos.2 (aP y hy)
  have dp (y : Ang) (hy : y∈O) : 0<d y := Real.sqrt_pos.2 (dP y hy)
  have cc : ContinuousOn c O := Real.continuous_sqrt.comp_continuousOn Ac
  have dc : ContinuousOn d O := Real.continuous_sqrt.comp_continuousOn Dc
  let a (y : Ang) := (c y)⁻¹ • e
  let b (y : Ang) := (s/(d y)) • u y
  refine ⟨a,b,(cc.inv₀ (fun y hy=>(cp y hy).ne')).smul continuousOn_const,
    (continuousOn_const.div dc (fun y hy=>(dp y hy).ne')).smul uc,?_⟩
  intro y hy
  have c2 : c y*c y=A y := by
    rw [←sq]
    exact Real.sq_sqrt (aP y hy).le
  have d2 : d y*d y=D y := by
    rw [←sq]
    exact Real.sq_sqrt (dP y hy).le
  have cx : K y e (u y)=0 := by
    have t : K y e (u y)=B y-H y*A y := by
      simp only [u,map_sub,map_smul,smul_eq_mul,A,B]
    rw [t]
    dsimp only [H]
    field_simp [(aP y hy).ne']
    ring
  have au : K y (a y) (a y)=1 := by
    have eq : K y (a y) (a y)=(c y)⁻¹*((c y)⁻¹*A y) := by
      simp only [a,map_smul,smul_apply,smul_eq_mul,A]
    rw [eq,←c2]
    field_simp [(cp y hy).ne']
  have bu : K y (b y) (b y)=1 := by
    have eq : K y (b y) (b y)=(s/d y)*((s/d y)*D y) := by
      simp only [b,map_smul,smul_apply,smul_eq_mul,D]
    rw [eq,←d2]
    calc
      _=s*s := by field_simp [(dp y hy).ne'] <;> ring
      _=1 := sunit
  have orth : K y (a y) (b y)=0 := by
    simp only [a,b,map_smul,smul_apply,smul_eq_mul,cx,mul_zero]
  have ata : (a y).1=(c y)⁻¹ := by simp [a,e]
  have atb : (a y).2=0 := by simp [a,e]
  have btb : (b y).2=s/d y := by
    change s/d y * (u y).2=s/d y
    rw [u2,mul_one]
  have det : s*((a y).1*(b y).2-(a y).2*(b y).1) = (c y)⁻¹*(d y)⁻¹ := by
    rw [ata,atb,btb,zero_mul,sub_zero,div_eq_mul_inv]
    calc
      _=s*s*((c y)⁻¹*(d y)⁻¹) := by ring
      _=_ := by rw [sunit,one_mul]
  exact ⟨au,bu,orth,(symmetric y hy _ _).trans orth,det.symm ▸ mul_pos (inv_pos.mpr (cp y hy)) (inv_pos.mpr (dp y hy))⟩

theorem the_actual_orthonormal_columns_in_their_native_room_write_the_entire_real_angle_line_in_the_same_measured_unit_bundle
    {X : Type*} [TopologicalSpace X] [ChartedSpace Ang X] [IsManifold Jℝ ∞ X]
    (γ : X→Ang→L[ℝ] Ang→L[ℝ]ℝ) (p : X) (U : Set Ang)
    (inside : U⊆(chartAt Ang p).target) (K : Ang→Ang→L[ℝ] Ang→L[ℝ]ℝ)
    (len : ∀ x,x∈(chartAt Ang p).source→∀v,
      actualNativeAngularMeasuredLength γ (actualNativeAngularTangentInverse p x v) =
        Real.sqrt (K (chartAt Ang p x) v v))
    (a b : Ang→Ang) (ac : ContinuousOn a U) (bc : ContinuousOn b U)
    (orth : ∀y∈U,K y (a y) (a y)=1 ∧ K y (b y) (b y)=1 ∧ K y (a y) (b y)=0 ∧ K y (b y) (a y)=0) :
    ∃ F : C(↥U×ℝ,ActualMeasuredNativeAngularDirection γ),
      (∀ y t,(F (y,t)).val = actualNativeAngularTangentInverse p ((chartAt Ang p).symm y.val)
        (Real.cos (Real.pi*t) • a y.val + Real.sin (Real.pi*t) • b y.val)) ∧
      (∀ y t,actualMeasuredNativeAngularBase γ (F (y,t))=(chartAt Ang p).symm y.val) ∧
      ∀ y t,F (y,t+1)=actualMeasuredNativeAngularOpposite γ (F (y,t)) := by
  let e := chartAt Ang p
  let T := actualNativeAngularTangentTrivialization p
  let x (y : ↥U) := e.symm y.val
  have own (y : ↥U) : x y∈e.source := e.map_target (inside y.property)
  have xc : Continuous x :=
    e.symm.continuousOn.comp_continuous continuous_subtype_val (fun y=>inside y.property)
  let v (q : ↥U×ℝ) := Real.cos (Real.pi*q.2) • a q.1.val+Real.sin (Real.pi*q.2) • b q.1.val
  have ac' : Continuous (fun q : ↥U×ℝ=>a q.1.val) :=
    ac.comp_continuous (continuous_subtype_val.comp continuous_fst) (fun q=>q.1.property)
  have bc' : Continuous (fun q : ↥U×ℝ=>b q.1.val) :=
    bc.comp_continuous (continuous_subtype_val.comp continuous_fst) (fun q=>q.1.property)
  have vc : Continuous v := by
    have c : Continuous (fun q : ↥U×ℝ=>Real.pi*q.2) :=
      continuous_const.mul continuous_snd
    exact ((Real.continuous_cos.comp c).smul ac').add ((Real.continuous_sin.comp c).smul bc')
  let j (q : ↥U×ℝ) := actualNativeAngularTangentInverse p (x q.1) (v q)
  have jc : Continuous j :=
    T.continuousOn_symm.comp_continuous ((xc.comp continuous_fst).prodMk vc)
      (fun q=>show (x q.1,v q)∈T.baseSet×ˢ(univ:Set Ang) from ⟨own q.1,mem_univ _⟩)
  have pay (q : ↥U×ℝ) : actualNativeAngularMeasuredLength γ (j q)=1 := by
    change actualNativeAngularMeasuredLength γ (actualNativeAngularTangentInverse p (x q.1) (v q))=1
    rw [len (x q.1) (own q.1) (v q)]
    change Real.sqrt (K (e (e.symm q.1.val)) (v q) (v q))=1
    rw [e.right_inv (inside q.1.property)]
    obtain ⟨a₁,b₁,c₁,d₁⟩ := orth q.1.val q.1.property
    have e : K q.1.val (v q) (v q)=1 := by
      simp only [v,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,a₁,b₁,c₁,d₁,mul_zero,mul_one,zero_add,add_zero]
      nlinarith only [Real.sin_sq_add_cos_sq (Real.pi*q.2)]
    change Real.sqrt (K q.1.val (v q) (v q))=1
    rw [e,Real.sqrt_one]
  let F : C(↥U×ℝ,ActualMeasuredNativeAngularDirection γ) := ⟨fun q=>⟨j q,pay q⟩,jc.subtype_mk _⟩
  refine ⟨F,fun _ _=>rfl,fun _ _=>rfl,?_⟩
  intro y t
  have hv : v (y,t+1)= -v (y,t) := by
    change Real.cos (Real.pi*(t+1)) • a y.val+Real.sin (Real.pi*(t+1)) • b y.val=_
    rw [show Real.pi*(t+1)=Real.pi*t+Real.pi by ring,Real.cos_add_pi,Real.sin_add_pi]
    simp only [v,neg_smul,neg_add_rev,add_comm]
  apply Subtype.ext
  change Bundle.TotalSpace.mk (x y) (T.symm (x y) (v (y,t+1))) =
    Bundle.TotalSpace.mk (x y) (-(T.symm (x y) (v (y,t))))
  rw [hv,←T.symmL_apply (R:=ℝ) (show x y∈T.baseSet from own y),map_neg,T.symmL_apply (R:=ℝ) (show x y∈T.baseSet from own y)]

#print axioms the_true_two_coordinate_columns_of_one_measured_angular_room_supply_an_actual_continuous_orthonormal_pair_with_the_prescribed_sign
#print axioms the_actual_orthonormal_columns_in_their_native_room_write_the_entire_real_angle_line_in_the_same_measured_unit_bundle
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
