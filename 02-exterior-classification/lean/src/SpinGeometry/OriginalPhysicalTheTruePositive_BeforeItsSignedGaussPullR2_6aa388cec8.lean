import C30RSeatSpin.OriginalPhysicalTheSameWholeRegularCofinalCollarsAttachTheirOriginalOrbitAndReadTheExactSignedProductsR2

/-! The new finite face carries the original quotient point, not a new
orbit label. Read it from the same positive angular radius and the
literal closed-tail coordinates of the cofinal regular collar. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology TopologicalSpace Tod3.SpinEnd
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem c30rTod2_the_original_positive_attached_point_at_a_true_regular_coordinate_has_the_same_literal_native_spatial_inverse
    {X Q Z Y:Type*}[TopologicalSpace X][TopologicalSpace Q][TopologicalSpace Y]
    (W:ActualTopologicalProductCollar Q Y)(reg:OpenPartialHomeomorph Q (ℝ×Y))
    (regSrc:(W.U:Set Q)⊆reg.source)
    (regVal:∀q:W.U,(W.coordinates q).1=(reg q.val).2 ∧
      Real.exp (-(W.coordinates q).2.val)=(reg q.val).1)
    (P:Set X)(E:P≃ₜQ)(project:X→Z)(old:Q→Z)(inj:Injective old)
    (linked:∀q:Q,project (E.symm q).val=old q):
    let L:=Real.exp (-W.lower)
    ∀attach:Y×Ico (0:ℝ) L→Z,
    (∀q:W.U,old q.val=attach ((W.coordinates q).1,
      ⟨Real.exp (-(W.coordinates q).2.val),⟨(Real.exp_pos _).le,
        Real.exp_lt_exp.mpr (neg_lt_neg (W.coordinates q).2.property)⟩⟩)) →
    ∀(x:P)(s:ℝ)(u:Y)(sp:0<s)(sl:s<L),project x.val=attach (u,⟨s,sp.le,sl⟩) →
      E x∈W.U ∧ E x∈reg.source ∧ reg (E x)=(s,u) ∧ E x=reg.symm (s,u):=by
  intro L attach oldIn x s u sp sl r
  have sL : Real.log s < -W.lower:=Real.exp_lt_exp.mp (by rwa [Real.exp_log sp])
  have slg : W.lower < -Real.log s:=by linarith only [sL]
  let a:Y×Ioi W.lower:=(u,⟨-Real.log s,slg⟩)
  let q:=W.coordinates.symm a
  have wr:W.coordinates q=a:=W.coordinates.apply_symm_apply _
  have wa:(W.coordinates q).1=u:=congrArg Prod.fst wr
  have wz:Real.exp (-(W.coordinates q).2.val)=s:=by
    rw [wr]
    change Real.exp (-(-Real.log s))=s
    rw [neg_neg,Real.exp_log sp]
  have qo:old q.val=attach (u,⟨s,sp.le,sl⟩):=by
    refine (oldIn q).trans (congrArg attach ?_)
    exact Prod.ext wa (Subtype.ext wz)
  have oldEq:old (E x)=project x.val:=by
    have h:=(linked (E x)).symm
    rwa [E.symm_apply_apply] at h
  have same:E x=q.val:=inj (oldEq.trans (r.trans qo.symm))
  have qs:q.val∈reg.source:=regSrc q.property
  have qr:reg q.val=(s,u):=
    Prod.ext ((regVal q).2.symm.trans wz) ((regVal q).1.symm.trans wa)
  rw [same]
  exact ⟨q.property,qs,qr,by rw [←qr,reg.left_inv qs]⟩

theorem c30rTod2_the_true_inverse_regular_radius_and_same_bounded_physical_meridian_necessarily_read_the_already_selected_height
    {Q Y:Type*}[TopologicalSpace Q][TopologicalSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(act:ℝ→Y→Y)(w:Q→ℝ)(κ sign B:ℝ)
    (sq:sign^2=1)(h:ℝ×Y→ℝ)(r s:ℝ)(y:Y)(v:ℝ)(dp:0<r)
    (radius:r*Real.cosh (κ*h (r,y))=s)
    (root:∀t∈Icc (-B) B,t=sign*w (e.symm (-Real.log r,act (-t) y))↔t=h (r,y))
    (vB:v∈Icc (-B) B)(phys:sign*v=w (e.symm (-Real.log r,act (-v) y))):
    r≤s ∧ v=h (r,y):=by
  have hh:1≤Real.cosh (κ*h (r,y)):=by
    let t:=κ*h (r,y)
    let A:=Real.exp t
    let B:=Real.exp (-t)
    have AB:A*B=1:=by
      change Real.exp t*Real.exp (-t)=1
      rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    have E:(A-1)^2*B=A+B-2:=by
      calc
        _=A*(A*B)+B-2*(A*B):=by ring
        _=_:=by rw [AB,mul_one,mul_one]
    have N:0≤A+B-2:=E ▸ mul_nonneg (sq_nonneg (A-1)) (Real.exp_pos _).le
    change 1≤Real.cosh t
    rw [Real.cosh_eq]
    change 1≤(A+B)/2
    linarith only [N]
  have rr:r≤s:=by
    rw [←radius]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh dp.le
  have sg:sign*sign=1:=by simpa only [pow_two] using sq
  have hv:v=sign*w (e.symm (-Real.log r,act (-v) y)):=by
    rw [←phys,←mul_assoc,sg,one_mul]
  exact ⟨rr,(root v vB).mp hv⟩

end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.c30rTod2_the_original_positive_attached_point_at_a_true_regular_coordinate_has_the_same_literal_native_spatial_inverse
#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.c30rTod2_the_true_inverse_regular_radius_and_same_bounded_physical_meridian_necessarily_read_the_already_selected_height
