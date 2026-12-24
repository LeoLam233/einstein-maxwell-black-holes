import C30RSeatSpin.OriginalPhysicalTheCanonicalRegularFiniteRadiusWritesItsOwnCofinalLogCollarWithoutChangingItsActualAnglesR3
import C30RSeatSpin.OriginalPhysicalTheSameBoundedFiniteMeridianKeepsItsOriginalCofinalDeepTailAndItsOwnNewRegularRadiusR2

/-! The canonical regular normal, not the old material radius, writes
the finite reflecting cap. The bounded physical rapidity proves actual
cofinality with the same marked stationary logarithmic end. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology SpinEnd
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem the_same_actual_finite_meridian_gives_its_regular_reflection_one_cofinal_log_collar_without_changing_its_old_normalized_end_label
    {Q C:Type*} [TopologicalSpace Q] [TopologicalSpace C]
    (T : ActualTopologicalProductCollar Q C)
    (e k : OpenPartialHomeomorph Q (ℝ×C)) (b c B:ℝ) (cp:0<c)
    (tar:k.target=Ioo (0:ℝ) c×ˢ(univ:Set C))
    (oldRoom : ∀ q : Q, q ∈ T.U ↔ q ∈ e.source ∧ T.lower < (e q).1)
    (oldRead : ∀ q : T.U, (T.coordinates q).2.val = (e q.val).1)
    (τ:Q→ℝ)
    (range : ∀ q ∈ e.source, b < (e q).1 → |τ q| ≤ B) :
    let r (q:Q):ℝ:=Real.exp (-(e q).1)
    let x (q:Q):ℝ:=r q*Real.cosh (τ q)
    (∀ q, q ∈ k.source ↔ q ∈ e.source ∧ b < (e q).1 ∧ 0 < x q ∧ x q < c) →
    (∀ q ∈ k.source, (k q).1 = x q) →
    ∃ W : ActualTopologicalProductCollar Q C,
      ((W.U:Set Q)⊆k.source) ∧ ((W.U:Set Q)⊆T.U) ∧
      (∀ q : W.U, ((W.coordinates q).1 = (k q.val).2) ∧
        Real.exp (-(W.coordinates q).2.val)=(k q.val).1) ∧
      ∀ t : ℝ, W.lower < t → ∃ s : ℝ, T.lower < s ∧
        (actualSpinTrueOpenTailAbovePhysicalHeight T s : Set Q)⊆
          (actualSpinTrueOpenTailAbovePhysicalHeight W t : Set Q) := by
  intro r x src k_read
  let U : TopologicalSpace.Opens Q := ⟨k.source,k.open_source⟩
  let V : U≃ₜ C×Ioo (0:ℝ) c :=
    (k.toHomeomorphSourceTarget.trans (Homeomorph.setCongr tar)).trans
      ((Homeomorph.Set.prod (Ioo (0:ℝ) c) (univ:Set C)).trans
        (((Homeomorph.refl (Ioo (0:ℝ) c)).prodCongr (Homeomorph.Set.univ C)).trans
          (Homeomorph.prodComm _ _)))
  have Vread (q:U) : (V q).1=(k q.val).2 ∧ (V q).2.val=(k q.val).1 := ⟨rfl,rfl⟩
  let raw (s:ℝ):Set Q:={q|q∈e.source∧r q≤s}
  have physical :
    Monotone raw ∧ (∀q∈k.source,q∈raw (k q).1) ∧
      ∃d:ℝ,0<d ∧ d<Real.exp (-b) ∧ raw d⊆k.source :=
    the_actual_bounded_finite_meridian_keeps_one_earlier_whole_raw_closed_tail_inside_its_own_open_regular_collar
      e k b c B cp τ range src k_read
  obtain ⟨mono,owns,s₀,s₀p,_s₀b,enter⟩:=physical
  let d:=min s₀ (Real.exp (-T.lower)/2)
  have dp:0<d:=lt_min s₀p (half_pos (Real.exp_pos _))
  have D : d<Real.exp (-T.lower):=(min_le_right _ _).trans_lt (half_lt_self (Real.exp_pos _))
  have closedRaw (s:ℝ) (sp:0<s) (sd:s<d) : IsClosed (raw s) := by
    have ls : T.lower< -Real.log s := by
      have l := (Real.log_lt_iff_lt_exp sp).mpr (sd.trans D)
      linarith only [l]
    have hc := T.closedTail (-Real.log s) ls
    convert hc using 1
    ext q
    constructor
    · rintro ⟨he,hR⟩
      have hh : Real.exp (-(e q).1)≤Real.exp (Real.log s):=by
        rwa [Real.exp_log sp]
      have le := Real.exp_le_exp.mp hh
      have hs : -Real.log s≤(e q).1 := by linarith only [le]
      let hq:q∈T.U:=(oldRoom q).mpr ⟨he,ls.trans_le hs⟩
      refine ⟨hq,?_⟩
      rw [oldRead ⟨q,hq⟩]
      exact hs
    · rintro ⟨hq,H⟩
      rw [oldRead ⟨q,hq⟩] at H
      refine ⟨((oldRoom q).mp hq).1,?_⟩
      change Real.exp (-(e q).1)≤s
      rw [←Real.exp_log sp]
      exact Real.exp_le_exp.mpr (by linarith only [H])
  have inU : raw d⊆(U:Set Q) := (mono (min_le_left _ _)).trans enter
  have same (q:U) : q.val∈raw (V q).2.val := (Vread q).2.symm ▸ owns q.val q.property
  obtain ⟨a₀,a₀p,localClosed⟩ :=
    the_same_regular_positive_finite_collar_has_its_own_closed_small_radius_sets_from_the_cofinal_old_physical_tail
      U c d dp V raw mono closedRaw inU same
  let a := (min a₀ (min c d))/2
  have ap : 0<a := half_pos (lt_min a₀p (lt_min cp dp))
  have aa : a<min a₀ (min c d) := half_lt_self (lt_min a₀p (lt_min cp dp))
  have ac : a≤c := aa.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ad : a<d := aa.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨W,lower,domain,read⟩ :=
    the_actual_small_positive_regular_half_room_is_its_own_log_collar_with_unchanged_material_angles_and_closed_normal_sublevels
      U c a ap ac V (fun s sp sa=>localClosed s sp (sa.trans (aa.trans_le (min_le_left _ _))))
  have srcW : (W.U:Set Q)⊆k.source := fun q h=>((domain q).mp h).choose
  have qread (q:W.U) : (W.coordinates q).1=(k q.val).2 ∧
      Real.exp (-(W.coordinates q).2.val)=(k q.val).1 := by
    let z:U:=⟨q.val,srcW q.property⟩
    obtain ⟨hangle,hr⟩:=read q z.property
    exact ⟨hangle.trans (Vread z).1,hr.trans (Vread z).2⟩
  have inside : (W.U:Set Q)⊆(T.U:Set Q) := by
    intro q h
    obtain ⟨g,ga⟩:=(domain q).mp h
    rw [(Vread ⟨q,g⟩).2] at ga
    obtain ⟨he,hR⟩:=owns q g
    have hh : Real.exp (-(e q).1)< Real.exp (-T.lower) :=
      hR.trans_lt (ga.trans (ad.trans D))
    have k := Real.exp_lt_exp.mp hh
    exact (oldRoom q).mpr ⟨he,by linarith only [k]⟩
  refine ⟨W,srcW,inside,qread,?_⟩
  intro t tl
  have ta : Real.exp (-t)<a := by
    rw [lower] at tl
    rw [←Real.exp_log ap]
    exact Real.exp_lt_exp.mpr (by linarith only [tl])
  let s := max (max b T.lower) (t+B)+1
  have hb : b<s := ((le_max_left b T.lower).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have hT : T.lower<s := ((le_max_right b T.lower).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have hs : t+B<s := (le_max_right _ _).trans_lt (lt_add_one _)
  refine ⟨s,hT,?_⟩
  intro q hq
  obtain ⟨hqT,old⟩:=(actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate T s q).mp hq
  rw [oldRead ⟨q,hqT⟩] at old
  have oe := ((oldRoom q).mp hqT).1
  have before : b<(e q).1 := hb.trans old
  obtain ⟨HL,HR⟩ := abs_le.mp (range q oe before)
  have coshB : Real.cosh (τ q)≤Real.exp B:=by
    rw [Real.cosh_eq]
    have P:=Real.exp_le_exp.mpr HR
    have Qneg := Real.exp_le_exp.mpr (show -(τ q)≤B from by linarith only [HL])
    linarith only [P,Qneg]
  have small : x q<Real.exp (-t) := by
    calc
      x q ≤ Real.exp (-(e q).1)*Real.exp B :=
        mul_le_mul_of_nonneg_left coshB (Real.exp_pos _).le
      _ = Real.exp (-(e q).1+B) := (Real.exp_add _ _).symm
      _ < _ := Real.exp_lt_exp.mpr (by linarith only [old,hs])
  have xpos:0<x q:=mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  let g : q∈U:=(src q).mpr ⟨oe,before,xpos,small.trans (ta.trans_le ac)⟩
  have ra : (k q).1 < a := (k_read q g).trans_lt (small.trans ta)
  let wq:q∈W.U:=(domain q).mpr ⟨g,((Vread ⟨q,g⟩).2).trans_lt ra⟩
  apply (actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate W t q).mpr
  refine ⟨wq,?_⟩
  have S : Real.exp (-(W.coordinates ⟨q,wq⟩).2.val)<Real.exp (-t) := by
    rw [(qread ⟨q,wq⟩).2,k_read q g]
    exact small
  have P := Real.exp_lt_exp.mp S
  linarith only [P]

#print axioms the_same_actual_finite_meridian_gives_its_regular_reflection_one_cofinal_log_collar_without_changing_its_old_normalized_end_label
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
