import TOD4_HORIZONTAL_CONTACT_POLYNOMIAL_R4

/-! Uniform positivity on the raw trace-free coefficient sphere.
The open neighborhood includes zero first charge p=j=0. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.PairedGeometry
open scoped Topology
noncomputable section

theorem contactUnknownTracefree_closed : IsClosed contactUnknownTracefree := by
  have hK : IsClosed (⋂ i : Fin 3, ⋂ j : Fin 3,
      {S : ContactUnknown | S.1 i j=S.1 j i}) := by
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hTr : IsClosed {S : ContactUnknown | S.1 0 0+S.1 1 1+S.1 2 2=0} :=
    isClosed_eq (by fun_prop) continuous_const
  convert hK.inter hTr using 1
  ext S
  simp only [contactUnknownTracefree,mem_ofPred_eq,mem_inter_iff,mem_iInter]

theorem contactUnknownTracefree_smul (a : ℝ) (S : ContactUnknown)
    (h : S∈contactUnknownTracefree) : a • S∈contactUnknownTracefree := by
  have hw : (∀ i j,S.1 i j=S.1 j i) ∧ S.1 0 0+S.1 1 1+S.1 2 2=0 := h
  change (∀ i j,(a • S).1 i j=(a • S).1 j i) ∧
    (a • S).1 0 0+(a • S).1 1 1+(a • S).1 2 2=0
  constructor
  · intro i j
    change a*S.1 i j=a*S.1 j i
    rw [hw.1 i j]
  · change a*S.1 0 0+a*S.1 1 1+a*S.1 2 2=0
    linear_combination a*hw.2

theorem contactUnknownTracefree_unit_nonempty :
    (contactUnknownTracefree ∩ Metric.sphere 0 1).Nonempty := by
  let u : ContactUnknown := (0,(fun _=>1),0,0)
  have hn : u≠0 := by
    intro h
    have h' := congrArg (fun q : ContactUnknown=>q.2.1 0) h
    norm_num [u] at h'
  have hU : u∈contactUnknownTracefree := by
    change (∀ _ _ : Fin 3,(0:ℝ)=0) ∧ (0:ℝ)+0+0=0
    simp
  refine ⟨‖u‖⁻¹ • u,contactUnknownTracefree_smul _ _ hU,?_⟩
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hn)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem horizontalContact_polynomial_uniform_near
    (m r p j b : ℝ) (X : V3) (hm : 0<m) (hr : 0<r)
    (hR : r=1-(p^2+j^2)/2) (hMass : sq3 X+b^2≤2*m*r) :
    ∃ e>0,∃ κ>0,∀ z : ContactCoeff,dist z (m,m,r,p,j,b,X)<e →
      ∀ S : ContactUnknown,S∈contactUnknownTracefree → κ*‖S‖^2 ≤ weightedContactQuadratic z S := by
  have hCompact : IsCompact (contactUnknownTracefree ∩ Metric.sphere 0 1) :=
    (isCompact_sphere (0 : ContactUnknown) 1).of_isClosed_subset
      (contactUnknownTracefree_closed.inter Metric.isClosed_sphere) inter_subset_right
  have hAt (S : ContactUnknown) (hS : S∈contactUnknownTracefree) (hN : ‖S‖=1) :
      0<weightedContactQuadratic (m,m,r,p,j,b,X) S := by
    have hT : (∀ i j,S.1 i j=S.1 j i) ∧ S.1 0 0+S.1 1 1+S.1 2 2=0 := hS
    have hs : ¬ (S.1=0 ∧ S.2.1=0 ∧ S.2.2.1=0 ∧ S.2.2.2=0) := by
      rcases S with ⟨K,c,E,B⟩
      rintro ⟨hK,hc,hE,hB⟩
      have h0 : (K,c,E,B)= (0 : ContactUnknown) := by
        change (K,c,E,B)=(0,0,0,0)
        exact Prod.ext hK (Prod.ext hc (Prod.ext hE hB))
      rw [h0,norm_zero] at hN
      norm_num at hN
    have h := horizontalContact_zero_quadratic_positive m r p j b X S.1 S.2.1 S.2.2.1 S.2.2.2
      hm hr hR hMass hT.1 hT.2 hs
    change 0<contactWeightedZeroJ m m r p j b X S.1 S.2.1 S.2.2.1 S.2.2.2
    rw [←contactWeightedZeroJ_read _ _ _ _ _ _ _ _ _ _ _ hm.ne' hr.ne']
    positivity
  have hzero (z : ContactCoeff) : weightedContactQuadratic z 0=0 := by
    have h := weightedContactQuadratic_homogeneous z 0 0
    simpa using h
  exact contactQuadratic_near_coercive weightedContactQuadratic (m,m,r,p,j,b,X)
    contactUnknownTracefree hCompact contactUnknownTracefree_unit_nonempty
    (fun _ _ _ => weightedContactQuadratic_continuous.continuousAt) hAt
    (fun S hS _ => contactUnknownTracefree_smul _ S hS)
    weightedContactQuadratic_homogeneous hzero

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.contactUnknownTracefree_closed
#print axioms EMClassification.Tod4.horizontalContact_polynomial_uniform_near