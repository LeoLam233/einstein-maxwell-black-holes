import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UnitInterval

/-! A genuinely embedded pair of closed disks meeting along their
complete common rim identifies the same physical carrier with a
sphere. A possibly non-smooth rim change is extended using the compact
radial quotient of the genuine disk. This is a topological marking,
not a smooth change of the original angular coordinates. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Metric Topology unitInterval
open scoped Topology
noncomputable section
set_option autoImplicit false

abbrev ActualAngularClosedDisk := closedBall (0:ℂ) 1
abbrev ActualAngularDiskRim := sphere (0:ℂ) 1
def actualTopologicalAngularStandardSphere : Set (Prod ℝ Complex) :=
  {z | z.1^2+‖z.2‖^2=1}
local notation "D" => ActualAngularClosedDisk
local notation "Rim" => ActualAngularDiskRim
local notation "S₂" => actualTopologicalAngularStandardSphere

private theorem native_same_compact_parameter_two_fibre_identifications_give_one_homeomorphism
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [T2Space Y] [T2Space Z]
    (p : X→Y) (q : X→Z) (pc : Continuous p) (qc : Continuous q)
    (ps : Surjective p) (qs : Surjective q) (same : ∀ u v,p u=p v↔q u=q v) :
    ∃ e : Y≃ₜ Z,∀ x,e (p x)=q x := by
  let F (y : Y) := q (Classical.choose (ps y))
  let G (z : Z) := p (Classical.choose (qs z))
  have Fp (x : X) : F (p x)=q x :=
    (same _ _).1 (Classical.choose_spec (ps (p x)))
  have Gq (x : X) : G (q x)=p x :=
    (same _ _).2 (Classical.choose_spec (qs (q x)))
  have Fc : Continuous F := by
    apply (pc.isClosedMap.isQuotientMap pc ps).continuous_iff.mpr
    have e : F ∘ p=q := funext Fp
    rwa [e]
  have Gc : Continuous G := by
    apply (qc.isClosedMap.isQuotientMap qc qs).continuous_iff.mpr
    have e : G ∘ q=p := funext Gq
    rwa [e]
  let E : Y≃ₜ Z := {
    toFun := F
    invFun := G
    left_inv := by rintro y; obtain ⟨x,rfl⟩:=ps y; rw [Fp,Gq]
    right_inv := by rintro z; obtain ⟨x,rfl⟩:=qs z; rw [Gq,Fp]
    continuous_toFun := Fc
    continuous_invFun := Gc }
  exact ⟨E,Fp⟩

private theorem native_disk_rim_is_unit (z : Rim) : ‖z.val‖=1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using z.property

private theorem native_closed_disk_norm (z : D) : ‖z.val‖≤1 := by
  simpa only [Metric.mem_closedBall,dist_zero_right] using z.property

def native_actual_rim_in_disk (v : Rim) : D :=
  ⟨v.val,by
    rw [Metric.mem_closedBall,dist_zero_right,native_disk_rim_is_unit v]⟩

private def native_disk_radial_quotient (z : unitInterval×Rim) : D :=
  ⟨z.1.val • z.2.val,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg z.1.property.1,
      native_disk_rim_is_unit,mul_one]
    exact z.1.property.2⟩

private theorem native_disk_radial_quotient_norm (z : unitInterval×Rim) :
    ‖(native_disk_radial_quotient z).val‖=z.1.val := by
  change ‖z.1.val • z.2.val‖=z.1.val
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg z.1.property.1,native_disk_rim_is_unit,mul_one]

private theorem native_disk_radial_quotient_surj : Surjective native_disk_radial_quotient := by
  intro z
  by_cases nz : z.val=0
  · let w : Rim := ⟨1,by simp [Metric.mem_sphere]⟩
    exact ⟨(0,w),Subtype.ext (by change (0:ℝ)•w.val=z.val; rw [zero_smul,nz])⟩
  · have r : 0<‖z.val‖ := norm_pos_iff.mpr nz
    let b : unitInterval := ⟨‖z.val‖,r.le,native_closed_disk_norm z⟩
    let w : Rim := ⟨‖z.val‖⁻¹ • z.val,by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr r),inv_mul_cancel₀ r.ne']⟩
    refine ⟨(b,w),Subtype.ext ?_⟩
    change ‖z.val‖ • (‖z.val‖⁻¹ • z.val)=z.val
    rw [smul_smul,mul_inv_cancel₀ r.ne',one_smul]

private theorem native_disk_radial_quotient_continuous : Continuous native_disk_radial_quotient :=
  ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private theorem native_disk_radial_quotient_fibres (p q : unitInterval×Rim) :
    native_disk_radial_quotient p=native_disk_radial_quotient q↔p.1=q.1 ∧ (p.1.val=0∨p.2=q.2) := by
  constructor
  · intro h
    have m := congrArg (fun x : D=>‖x.val‖) h
    rw [native_disk_radial_quotient_norm,native_disk_radial_quotient_norm] at m
    have radius : p.1=q.1 := Subtype.ext m
    refine ⟨radius,?_⟩
    by_cases e : p.1.val=0
    · exact Or.inl e
    · right
      apply Subtype.ext
      have line : p.1.val • p.2.val=q.1.val • q.2.val := congrArg Subtype.val h
      rw [←radius] at line
      have cancel := congrArg (fun x : ℂ=>p.1.val⁻¹ • x) line
      simpa only [smul_smul,inv_mul_cancel₀ e,one_smul] using cancel
  · rintro ⟨radius,zero|angles⟩
    · apply Subtype.ext
      change p.1.val•p.2.val=q.1.val•q.2.val
      rw [←radius,zero,zero_smul,zero_smul]
    · exact congrArg native_disk_radial_quotient (Prod.ext radius angles)

theorem the_same_genuine_circle_homeomorphism_extends_to_the_actual_closed_disk_with_exact_rim_values
    (h : Rim≃ₜ Rim) : ∃ E : D≃ₜ D,∀ z : Rim,E (native_actual_rim_in_disk z)=native_actual_rim_in_disk (h z) := by
  letI : CompactSpace Rim := isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) 1)
  let T : unitInterval×Rim≃ₜ unitInterval×Rim := (Homeomorph.refl unitInterval).prodCongr h
  let p := native_disk_radial_quotient
  let q := p ∘ T
  have same (u v : unitInterval×Rim) : p u=p v↔q u=q v := by
    change native_disk_radial_quotient u=native_disk_radial_quotient v↔
      native_disk_radial_quotient (T u)=native_disk_radial_quotient (T v)
    rw [native_disk_radial_quotient_fibres,native_disk_radial_quotient_fibres]
    change u.1=v.1 ∧ (u.1.val=0∨u.2=v.2)↔u.1=v.1 ∧ (u.1.val=0∨h u.2=h v.2)
    rw [h.injective.eq_iff]
  obtain ⟨E,read⟩ := native_same_compact_parameter_two_fibre_identifications_give_one_homeomorphism
    p q native_disk_radial_quotient_continuous (native_disk_radial_quotient_continuous.comp T.continuous)
    native_disk_radial_quotient_surj (native_disk_radial_quotient_surj.comp T.surjective) same
  refine ⟨E,?_⟩
  intro z
  have R := read (1,z)
  have ez (a : Rim) : p (1,a)=native_actual_rim_in_disk a := Subtype.ext (by change (1:ℝ)•a.val=a.val; exact one_smul ℝ _)
  change E (p (1,z))=p (1,h z) at R
  simpa only [ez] using R

private theorem native_disk_nonnegative_square_complement (z : D) : 0≤1-‖z.val‖^2 := by
  have A := native_closed_disk_norm z
  nlinarith [mul_nonneg (sub_nonneg.mpr A) (show 0≤1+‖z.val‖ by positivity)]

private def native_upper_closed_hemisphere_read (z : D) : S₂ :=
  ⟨(Real.sqrt (1-‖z.val‖^2),z.val),by
    change Real.sqrt (1-‖z.val‖^2)^2+‖z.val‖^2=1
    rw [Real.sq_sqrt (native_disk_nonnegative_square_complement z)]
    ring⟩

private def native_lower_closed_hemisphere_read (z : D) : S₂ :=
  ⟨(-Real.sqrt (1-‖z.val‖^2),z.val),by
    change (-Real.sqrt (1-‖z.val‖^2))^2+‖z.val‖^2=1
    rw [neg_sq,Real.sq_sqrt (native_disk_nonnegative_square_complement z)]
    ring⟩

private theorem native_two_closed_hemispheres_touch_exactly_on_the_whole_original_rim (p q : D) :
    native_upper_closed_hemisphere_read p=native_lower_closed_hemisphere_read q↔p=q∧p.val∈Rim := by
  constructor
  · intro h
    have eq : p=q := Subtype.ext (congrArg (fun q : S₂=>q.val.2) h)
    subst q
    have a := congrArg (fun p : S₂=>p.val.1) h
    change Real.sqrt (1-‖p.val‖^2)=-Real.sqrt (1-‖p.val‖^2) at a
    have e : Real.sqrt (1-‖p.val‖^2)=0 := by linarith
    have b := Real.sq_sqrt (native_disk_nonnegative_square_complement p)
    rw [e,zero_pow (by decide : 2≠0)] at b
    refine ⟨rfl,?_⟩
    rw [Metric.mem_sphere,dist_zero_right]
    have nz : ‖p.val‖^2=(1:ℝ)^2 := by
      calc
        ‖p.val‖^2 = 1 := by linarith only [b]
        _ = (1:ℝ)^2 := by norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 nz
  · rintro ⟨rfl,hr⟩
    have u := native_disk_rim_is_unit ⟨p.val,hr⟩
    apply Subtype.ext
    apply Prod.ext
    · change Real.sqrt (1-‖p.val‖^2)=-Real.sqrt (1-‖p.val‖^2)
      rw [u]; norm_num
    · rfl

theorem the_same_two_actual_closed_angular_disks_along_their_whole_native_rim_make_the_original_space_a_topological_sphere
    {X : Type*} [TopologicalSpace X] [T2Space X] (P Q : Set X)
    (cover : P∪Q=univ) (e₀ : D≃ₜ P) (e₁ : D≃ₜ Q)
    (border₀ : ∀ z : D,z.val∈Rim↔(e₀ z).val∈Q)
    (border₁ : ∀ z : D,z.val∈Rim↔(e₁ z).val∈P) :
    Nonempty (X ≃ₜ S₂) := by
  letI : CompactSpace Rim := isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) 1)
  letI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) 1)
  let head (r : Rim) : ↥(P∩Q : Set X) :=
    ⟨(e₀ (native_actual_rim_in_disk r)).val,(e₀ _).property,(border₀ _).1 r.property⟩
  let tail (r : Rim) : ↥(P∩Q : Set X) :=
    ⟨(e₁ (native_actual_rim_in_disk r)).val,(border₁ _).1 r.property,(e₁ _).property⟩
  have cR : Continuous native_actual_rim_in_disk := continuous_subtype_val.subtype_mk _
  have hc : Continuous head := (continuous_subtype_val.comp (e₀.continuous.comp cR)).subtype_mk _
  have tc : Continuous tail := (continuous_subtype_val.comp (e₁.continuous.comp cR)).subtype_mk _
  have hi : Injective head := by
    intro a b eq
    have e : (e₀ (native_actual_rim_in_disk a)).val=(e₀ (native_actual_rim_in_disk b)).val :=
      congrArg (fun z : ↥(P∩Q : Set X)=>z.val) eq
    have d := e₀.injective (Subtype.ext e)
    exact Subtype.ext (congrArg (fun z : D=>z.val) d)
  have ti : Injective tail := by
    intro a b eq
    have e : (e₁ (native_actual_rim_in_disk a)).val=(e₁ (native_actual_rim_in_disk b)).val :=
      congrArg (fun z : ↥(P∩Q : Set X)=>z.val) eq
    have d := e₁.injective (Subtype.ext e)
    exact Subtype.ext (congrArg (fun z : D=>z.val) d)
  have hs : Surjective head := by
    intro z
    let y := e₀.symm ⟨z.val,z.property.1⟩
    have eq : e₀ y=⟨z.val,z.property.1⟩ := e₀.apply_symm_apply _
    have fy : y.val∈Rim := (border₀ y).2 (eq.symm ▸ z.property.2)
    refine ⟨⟨y.val,fy⟩,Subtype.ext ?_⟩
    change (e₀ (native_actual_rim_in_disk ⟨y.val,fy⟩)).val=z.val
    rw [show native_actual_rim_in_disk ⟨y.val,fy⟩=y from Subtype.ext rfl]
    exact congrArg (fun w : ↥P => w.val) eq
  have ts : Surjective tail := by
    intro z
    let y := e₁.symm ⟨z.val,z.property.2⟩
    have eq : e₁ y=⟨z.val,z.property.2⟩ := e₁.apply_symm_apply _
    have fy : y.val∈Rim := (border₁ y).2 (eq.symm ▸ z.property.1)
    refine ⟨⟨y.val,fy⟩,Subtype.ext ?_⟩
    change (e₁ (native_actual_rim_in_disk ⟨y.val,fy⟩)).val=z.val
    rw [show native_actual_rim_in_disk ⟨y.val,fy⟩=y from Subtype.ext rfl]
    exact congrArg (fun w : ↥Q => w.val) eq
  obtain ⟨h,hread⟩ := native_same_compact_parameter_two_fibre_identifications_give_one_homeomorphism
    (id : Rim→Rim) tail continuous_id tc Function.surjective_id ts (fun _ _=>⟨fun e=>congrArg tail e,fun e=>ti e⟩)
  obtain ⟨g,gread⟩ := native_same_compact_parameter_two_fibre_identifications_give_one_homeomorphism
    (id : Rim→Rim) head continuous_id hc Function.surjective_id hs (fun _ _=>⟨fun e=>congrArg head e,fun e=>hi e⟩)
  obtain ⟨A,Arim⟩ := the_same_genuine_circle_homeomorphism_extends_to_the_actual_closed_disk_with_exact_rim_values
    (g.trans h.symm)
  have sameRim (z : D) (rz : z.val∈Rim) : (e₀ z).val=(e₁ (A z)).val := by
    let w : Rim := ⟨z.val,rz⟩
    have ze : native_actual_rim_in_disk w=z := Subtype.ext rfl
    have hEq : head w=tail (h.symm (g w)) := by
      have one : tail (h.symm (g w))=g w := (hread _).symm.trans (h.apply_symm_apply _)
      exact (gread w).symm.trans one.symm
    have rim := Arim w
    change A (native_actual_rim_in_disk w)=native_actual_rim_in_disk (h.symm (g w)) at rim
    rw [ze] at rim
    rw [rim]
    exact congrArg Subtype.val hEq
  let p : D⊕D→X := Sum.elim (fun z=>(e₀ z).val) (fun z=>(e₁ (A z)).val)
  let q : D⊕D→S₂ := Sum.elim native_upper_closed_hemisphere_read native_lower_closed_hemisphere_read
  have pc : Continuous p := continuous_sum_dom.mpr ⟨continuous_subtype_val.comp e₀.continuous,
    continuous_subtype_val.comp (e₁.continuous.comp A.continuous)⟩
  have qc : Continuous q := by
    apply continuous_sum_dom.mpr
    constructor
    · apply Continuous.subtype_mk
      change Continuous (fun z : D=>(Real.sqrt (1-‖z.val‖^2),z.val))
      fun_prop
    · apply Continuous.subtype_mk
      change Continuous (fun z : D=>(-Real.sqrt (1-‖z.val‖^2),z.val))
      fun_prop
  have ps : Surjective p := by
    intro x
    have here : x∈P∪Q := cover.symm ▸ mem_univ x
    rcases here with hp|hq
    · exact ⟨.inl (e₀.symm ⟨x,hp⟩),congrArg Subtype.val (e₀.apply_symm_apply _)⟩
    · refine ⟨.inr (A.symm (e₁.symm ⟨x,hq⟩)),?_⟩
      change (e₁ (A (A.symm (e₁.symm ⟨x,hq⟩)))).val=x
      rw [A.apply_symm_apply,e₁.apply_symm_apply]
  have qs : Surjective q := by
    intro s
    have size := s.property
    change s.val.1^2+‖s.val.2‖^2=1 at size
    have bound : ‖s.val.2‖≤1 := by
      by_contra! hd
      nlinarith only [size,sq_nonneg s.val.1,mul_pos (sub_pos.mpr hd) (show 0<‖s.val.2‖+1 by positivity)]
    let z : D := ⟨s.val.2,by simpa only [Metric.mem_closedBall,dist_zero_right] using bound⟩
    have sq : 1-‖z.val‖^2=s.val.1^2 := by change 1-‖s.val.2‖^2=s.val.1^2; linarith only [size]
    by_cases h : 0≤s.val.1
    · refine ⟨.inl z,Subtype.ext (Prod.ext ?_ rfl)⟩
      change Real.sqrt (1-‖z.val‖^2)=s.val.1
      rw [sq,Real.sqrt_sq_eq_abs,abs_of_nonneg h]
    · refine ⟨.inr z,Subtype.ext (Prod.ext ?_ rfl)⟩
      change -Real.sqrt (1-‖z.val‖^2)=s.val.1
      rw [sq,Real.sqrt_sq_eq_abs,abs_of_nonpos (le_of_not_ge h),neg_neg]
  have step (x y : D) : p (.inl x)=p (.inr y)↔q (.inl x)=q (.inr y) := by
    rw [show (q (.inl x)=q (.inr y))↔x=y∧x.val∈Rim from native_two_closed_hemispheres_touch_exactly_on_the_whole_original_rim x y]
    change (e₀ x).val=(e₁ (A y)).val↔_
    constructor
    · intro e
      have rq : (e₀ x).val∈Q := e.symm ▸ (e₁ (A y)).property
      have rx := (border₀ x).2 rq
      have ee : e₁ (A x)=e₁ (A y) := Subtype.ext ((sameRim x rx).symm.trans e)
      exact ⟨A.injective (e₁.injective ee),rx⟩
    · rintro ⟨rfl,rx⟩
      exact sameRim x rx
  have fibres (x y : D⊕D) : p x=p y↔q x=q y := by
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        constructor
        · intro h
          exact congrArg (fun z=>q (.inl z)) (e₀.injective (Subtype.ext h))
        · intro h
          exact congrArg (fun z=>p (.inl z)) (Subtype.ext (congrArg (fun z : S₂=>z.val.2) h))
      | inr y => exact step x y
    | inr x =>
      cases y with
      | inl y => exact ⟨fun h=>(step y x).1 h.symm |>.symm,fun h=>(step y x).2 h.symm |>.symm⟩
      | inr y =>
        constructor
        · intro h
          exact congrArg (fun z=>q (.inr z)) (A.injective (e₁.injective (Subtype.ext h)))
        · intro h
          exact congrArg (fun z=>p (.inr z)) (Subtype.ext (congrArg (fun z : S₂=>z.val.2) h))
  obtain ⟨E,_⟩ := native_same_compact_parameter_two_fibre_identifications_give_one_homeomorphism p q pc qc ps qs fibres
  exact ⟨E⟩

#print axioms the_same_genuine_circle_homeomorphism_extends_to_the_actual_closed_disk_with_exact_rim_values
#print axioms the_same_two_actual_closed_angular_disks_along_their_whole_native_rim_make_the_original_space_a_topological_sphere
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
