import C30RSeatSpin.OriginalPhysicalTheSameNormalizedLogAtlasSuppliesTheUnshiftedSpinDiracCollarsAndEveryActualCompactCut
import C30RSeatSpin.OriginalPhysicalTheSameRegularFiniteSublevelsAreClosedUsingTheirOwnEarlierOriginalPhysicalTail

/-! Change only the radius of an attached finite face to its actual regular
positive normal coordinate. The old escaping collars are kept separate.
This chart's logarithmic cuts have exactly the same positive normal
coordinate used in the actual finite reflecting room. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology SpinEnd
open scoped Topology
noncomputable section
set_option autoImplicit false

private def finiteRegularNegativeLogEquiv (a : ℝ) (ap : 0<a) :
    Ioo (0:ℝ) a ≃ₜ Ioi (-Real.log a) where
  toFun r := ⟨-Real.log r.val, by
    change -Real.log a < -Real.log r.val
    exact neg_lt_neg ((Real.log_lt_iff_lt_exp r.property.1).mpr (by
      simpa only [Real.exp_log ap] using r.property.2))⟩
  invFun s := ⟨Real.exp (-s.val),Real.exp_pos _,by
    have h : -Real.log a < s.val := s.property
    calc
      Real.exp (-s.val) < Real.exp (Real.log a) := Real.exp_lt_exp.mpr (by linarith only [h])
      _ = a := Real.exp_log ap⟩
  left_inv r := Subtype.ext (by
    change Real.exp (- -Real.log r.val)=r.val
    rw [neg_neg,Real.exp_log r.property.1])
  right_inv s := Subtype.ext (by
    change -Real.log (Real.exp (-s.val))=s.val
    rw [Real.log_exp,neg_neg])
  continuous_toFun := by
    have lc : Continuous (fun r : Ioo (0:ℝ) a => Real.log r.val) :=
      continuous_iff_continuousAt.2 (fun r=>
        (Real.continuousAt_log (ne_of_gt r.property.1)).comp continuous_subtype_val.continuousAt)
    exact lc.neg.subtype_mk _
  continuous_invFun := (Real.continuous_exp.comp continuous_subtype_val.neg).subtype_mk _

theorem the_actual_small_positive_regular_half_room_is_its_own_log_collar_with_unchanged_material_angles_and_closed_normal_sublevels
    {Q C : Type*} [TopologicalSpace Q] [TopologicalSpace C]
    (U : TopologicalSpace.Opens Q) (l a : ℝ) (ap : 0 < a) (al : a ≤ l)
    (v : U ≃ₜ C × Ioo (0:ℝ) l)
    (closed : ∀ r : ℝ, 0 < r → r < a →
      IsClosed {q : Q | ∃ h : q ∈ U, (v ⟨q,h⟩).2.val ≤ r}) :
    ∃ W : ActualTopologicalProductCollar Q C,
      W.lower= -Real.log a ∧
      (∀ q : Q, q ∈ W.U ↔ ∃ h : q ∈ U, (v ⟨q,h⟩).2.val < a) ∧
      ∀ q : W.U, ∀ hq : q.val ∈ U,
        (W.coordinates q).1=(v ⟨q.val,hq⟩).1 ∧
        Real.exp (-(W.coordinates q).2.val)=(v ⟨q.val,hq⟩).2.val := by
  let S : Set U := {q | (v q).2.val<a}
  have so : IsOpen S := isOpen_lt
    ((continuous_subtype_val.comp continuous_snd).comp v.continuous) continuous_const
  let T : TopologicalSpace.Opens Q := ⟨Subtype.val '' S,U.isOpen.isOpenMap_subtype_val _ so⟩
  have t_read (q : Q) : q ∈ T ↔ ∃ h : q ∈ U, (v ⟨q,h⟩).2.val < a := by
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.property,hp⟩
    · rintro ⟨h,ha⟩
      exact ⟨⟨q,h⟩,ha,rfl⟩
  let into (q:T) : U := ⟨q.val,((t_read q.val).mp q.property).choose⟩
  let widen (r:Ioo (0:ℝ) a) : Ioo (0:ℝ) l :=
    ⟨r.val,r.property.1,r.property.2.trans_le al⟩
  let widenProd (z:C×Ioo (0:ℝ) a) : C×Ioo (0:ℝ) l := (z.1,widen z.2)
  let V : T≃ₜ C×Ioo (0:ℝ) a := {
    toFun := fun q=>( (v (into q)).1,
      ⟨(v (into q)).2.val,(v (into q)).2.property.1,((t_read q.val).mp q.property).choose_spec⟩)
    invFun := fun z=>⟨(v.symm (widenProd z)).val,
      (t_read _).mpr ⟨(v.symm (widenProd z)).property,by
        change (v (v.symm (widenProd z))).2.val<a
        rw [v.apply_symm_apply]
        exact z.2.property.2⟩⟩
    left_inv := by
      intro q
      apply Subtype.ext
      change (v.symm (v (into q))).val=q.val
      exact congrArg (fun z:U=>z.val) (v.symm_apply_apply (into q))
    right_inv := by
      intro z
      apply Prod.ext
      · change (v (v.symm (widenProd z))).1=z.1
        rw [v.apply_symm_apply] <;> rfl
      · apply Subtype.ext
        change (v (v.symm (widenProd z))).2.val=z.2.val
        rw [v.apply_symm_apply] <;> rfl
    continuous_toFun := by
      have ic : Continuous into := continuous_subtype_val.subtype_mk _
      exact (continuous_fst.comp (v.continuous.comp ic)).prodMk
        (((continuous_subtype_val.comp continuous_snd).comp (v.continuous.comp ic)).subtype_mk _)
    continuous_invFun := by
      have wc : Continuous widenProd := continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
      exact ((continuous_subtype_val.comp v.symm.continuous).comp wc).subtype_mk _ }
  let coords := V.trans ((Homeomorph.refl C).prodCongr (finiteRegularNegativeLogEquiv a ap))
  have angles (q:T) (hq:q.val∈U) :
      (coords q).1=(v ⟨q.val,hq⟩).1 :=
    congrArg (fun y=> (v y).1) (Subtype.ext rfl : into q=⟨q.val,hq⟩)
  have logread (q:T) (hq:q.val∈U) :
      (coords q).2.val = -Real.log (v ⟨q.val,hq⟩).2.val :=
    congrArg (fun y=> -Real.log (v y).2.val) (Subtype.ext rfl : into q=⟨q.val,hq⟩)
  have closedTail (s:ℝ) (hs: -Real.log a<s) :
      IsClosed {q : Q | ∃ hq : q ∈ T, s ≤ (coords ⟨q,hq⟩).2.val} := by
    have dr : Real.exp (-s)<a := by
      exact (Real.exp_lt_exp.mpr (show -s < Real.log a from by linarith only [hs])).trans_le
        (Real.exp_log ap).le
    have bar:=closed (Real.exp (-s)) (Real.exp_pos _) dr
    convert bar using 1
    ext q
    constructor
    · rintro ⟨hq,bd⟩
      obtain ⟨hu,_⟩:=(t_read q).mp hq
      rw [logread ⟨q,hq⟩ hu] at bd
      refine ⟨hu,?_⟩
      rw [←Real.exp_log (v ⟨q,hu⟩).2.property.1]
      exact Real.exp_le_exp.mpr (by linarith only [bd])
    · rintro ⟨hu,bd⟩
      let ht:q∈T:=(t_read q).mpr ⟨hu,bd.trans_lt dr⟩
      refine ⟨ht,?_⟩
      rw [logread ⟨q,ht⟩ hu]
      have b : Real.exp (Real.log (v ⟨q,hu⟩).2.val)≤Real.exp (-s):=by
        rwa [Real.exp_log (v ⟨q,hu⟩).2.property.1]
      have l:=Real.exp_le_exp.mp b
      linarith only [l]
  let W : ActualTopologicalProductCollar Q C := {U:=T,lower:= -Real.log a,coordinates:=coords,closedTail:=closedTail}
  refine ⟨W,rfl,t_read,?_⟩
  intro q hq
  refine ⟨angles q hq,?_⟩
  change Real.exp (-(coords q).2.val)=_
  rw [logread q hq,neg_neg,Real.exp_log (v ⟨q.val,hq⟩).2.property.1]

#print axioms the_actual_small_positive_regular_half_room_is_its_own_log_collar_with_unchanged_material_angles_and_closed_normal_sublevels
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
